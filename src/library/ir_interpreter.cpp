/*
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sebastian Ullrich

A simple interpreter for evaluating λRC IR code.

Motivation
==========

Even with a JIT compiler, we still have a need for a simpler interpreter on platforms LLVM JIT does not support (i.e.
WebAssembly). Because this is mostly an edge case, we strive for simplicity instead of performance and thus reuse the
existing compiler IR instead of inventing something like a new bytecode format.

Implementation
==============

The interpreter mainly consists of a homogeneous stack of `value`s, which are either unboxed values or pointers to boxed
objects. The IR type system tells us which union member is active at any time. IR variables are mapped to stack
slots by adding the current base pointer to the variable index. Frame sizes are taken from the `DeclInfo` the IR
lowering computes for each declaration. Further stacks are used for storing join points and call
stack metadata. The interpreted IR is taken directly from the elab_environment. Whenever possible, we try to switch to native
code by checking for the mangled symbol via dlsym/GetProcAddress, which is also how we can call external functions
(which only works if the file declaring them has already been compiled). We always call the "boxed" versions of native
functions, which have a (relatively) homogeneous ABI that we can use without runtime code generation; see also
`call/lookup_symbol` below.

*/
#include <string>
#include <vector>
#include <cstdlib>
#include <deque>
#include <memory>
#include <mutex>
#include <shared_mutex>
#include <tuple>
#include <unordered_map>
#include <utility>
#ifdef LEAN_WINDOWS
#include <windows.h>
#include <psapi.h>
#else
#include <dlfcn.h>
#endif
#include "library/ir_interpreter.h"
#include "runtime/flet.h"
#include "runtime/apply.h"
#include "runtime/interrupt.h"
#include "runtime/io.h"
#include "runtime/option_ref.h"
#include "runtime/array_ref.h"
#include "kernel/trace.h"
#include "library/constants.h"
#include "library/time_task.h"
#include "library/ir_types.h"
#include "library/init_attribute.h"
#include "util/nat.h"
#include "util/option_declarations.h"
#include "util/name_hash_map.h"

#ifndef LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE
#define LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE true
#endif

namespace lean {
namespace ir {
// C++ wrappers of Lean data types

typedef object_ref lit_val;
typedef object_ref ctor_info;

type to_type(object * obj) {
    if (!is_scalar(obj)) throw exception("unsupported IRType");
    else return static_cast<type>(unbox(obj));
}
type cnstr_get_type(object_ref const & o, unsigned i) { return to_type(cnstr_get(o.raw(), i)); }

bool arg_is_irrelevant(arg const & a) { return is_scalar(a.raw()); }
var_id const & arg_var_id(arg const & a) { lean_assert(!arg_is_irrelevant(a)); return cnstr_get_ref_t<var_id>(a, 0); }

enum class lit_val_kind { Num, Str, ByteArray, Float, Float32 };
lit_val_kind lit_val_tag(lit_val const & l) { return static_cast<lit_val_kind>(cnstr_tag(l.raw())); }
nat const & lit_val_num(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Num); return cnstr_get_ref_t<nat>(l, 0); }
string_ref const & lit_val_str(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Str); return cnstr_get_ref_t<string_ref>(l, 0); }
byte_array_ref const & lit_val_byte_array(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::ByteArray); return cnstr_get_ref_t<byte_array_ref>(l, 0); }
uint64_t lit_val_float_bits(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Float); return cnstr_get_uint64(l.raw(), 0); }
uint32_t lit_val_float32_bits(lit_val const & l) { lean_assert(lit_val_tag(l) == lit_val_kind::Float32); return cnstr_get_uint32(l.raw(), 0); }

nat const & ctor_info_tag(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 1); }
nat const & ctor_info_size(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 2); }
nat const & ctor_info_usize(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 3); }
nat const & ctor_info_ssize(ctor_info const & c) { return cnstr_get_ref_t<nat>(c, 4); }

/* Return the only Bool scalar field in an object that has `num_obj_fields` object/usize fields */
static inline bool get_bool_field(object * o, unsigned num_obj_fields) {
    return cnstr_get_uint8(o, sizeof(void*)*num_obj_fields);
}

enum class expr_kind { Ctor, Reset, Reuse, Proj, UProj, SProj, FAp, PAp, Ap, Box, Unbox, Lit, IsShared, IsTaggedPtr };
expr_kind expr_tag(expr const & e) { return static_cast<expr_kind>(cnstr_tag(e.raw())); }
ctor_info const & expr_ctor_info(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ctor); return cnstr_get_ref_t<ctor_info>(e, 0); }
array_ref<arg> const & expr_ctor_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ctor); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
nat const & expr_reset_num_objs(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reset); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_reset_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reset); return cnstr_get_ref_t<var_id>(e, 1); }
var_id const & expr_reuse_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<var_id>(e, 0); }
ctor_info const & expr_reuse_ctor(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<ctor_info>(e, 1); }
bool expr_reuse_update_header(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return get_bool_field(e.raw(), 3); }
array_ref<arg> const & expr_reuse_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Reuse); return cnstr_get_ref_t<array_ref<arg>>(e, 2); }
nat const & expr_proj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Proj); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_proj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Proj); return cnstr_get_ref_t<var_id>(e, 1); }
nat const & expr_uproj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::UProj); return cnstr_get_ref_t<nat>(e, 0); }
var_id const & expr_uproj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::UProj); return cnstr_get_ref_t<var_id>(e, 1); }
nat const & expr_sproj_idx(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<nat>(e, 0); }
nat const & expr_sproj_offset(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<nat>(e, 1); }
var_id const & expr_sproj_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::SProj); return cnstr_get_ref_t<var_id>(e, 2); }
fun_id const & expr_fap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::FAp); return cnstr_get_ref_t<fun_id>(e, 0); }
array_ref<arg> const & expr_fap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::FAp); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
fun_id const & expr_pap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::PAp); return cnstr_get_ref_t<name>(e, 0); }
array_ref<arg> const & expr_pap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::PAp); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
/* The module declaring the callee of an `FAp`/`PAp`, as a borrowed `Name`. */
b_obj_res expr_app_mod(expr const & e) {
    lean_assert(expr_tag(e) == expr_kind::FAp || expr_tag(e) == expr_kind::PAp);
    return cnstr_get(e.raw(), 2);
}
var_id const & expr_ap_fun(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ap); return cnstr_get_ref_t<var_id>(e, 0); }
array_ref<arg> const & expr_ap_args(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Ap); return cnstr_get_ref_t<array_ref<arg>>(e, 1); }
type expr_box_type(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Box); return cnstr_get_type(e, 0); }
var_id const & expr_box_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Box); return cnstr_get_ref_t<var_id>(e, 1); }
var_id const & expr_unbox_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Unbox); return cnstr_get_ref_t<var_id>(e, 0); }
lit_val const & expr_lit_val(expr const & e) { lean_assert(expr_tag(e) == expr_kind::Lit); return cnstr_get_ref_t<lit_val>(e, 0); }
var_id const & expr_is_shared_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::IsShared); return cnstr_get_ref_t<var_id>(e, 0); }
var_id const & expr_is_tagged_ptr_obj(expr const & e) { lean_assert(expr_tag(e) == expr_kind::IsTaggedPtr); return cnstr_get_ref_t<var_id>(e, 0); }

typedef object_ref param;
var_id const & param_var(param const & p) { return cnstr_get_ref_t<var_id>(p, 0); }
bool param_borrow(param const & p) { return get_bool_field(p.raw(), 2); }
type param_type(param const & p) { return cnstr_get_type(p, 1); }

typedef object_ref alt_core;
enum class alt_core_kind { Ctor, Default };
alt_core_kind alt_core_tag(alt_core const & a) { return static_cast<alt_core_kind>(cnstr_tag(a.raw())); }
ctor_info const & alt_core_ctor_info(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Ctor); return cnstr_get_ref_t<ctor_info>(a, 0); }
fn_body const & alt_core_ctor_cont(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Ctor); return cnstr_get_ref_t<fn_body>(a, 1); }
fn_body const & alt_core_default_cont(alt_core const & a) { lean_assert(alt_core_tag(a) == alt_core_kind::Default); return cnstr_get_ref_t<fn_body>(a, 0); }

enum class fn_body_kind { VDecl, JDecl, Set, SetTag, USet, SSet, Inc, Dec, Del, Case, Ret, Jmp, Unreachable };
fn_body_kind fn_body_tag(fn_body const & a) { return is_scalar(a.raw()) ? static_cast<fn_body_kind>(unbox(a.raw())) : static_cast<fn_body_kind>(cnstr_tag(a.raw())); }
var_id const & fn_body_vdecl_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<var_id>(b, 0); }
type fn_body_vdecl_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_type(b, 1); }
expr const & fn_body_vdecl_expr(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<expr>(b, 2); }
fn_body const & fn_body_vdecl_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::VDecl); return cnstr_get_ref_t<fn_body>(b, 3); }
jp_id const & fn_body_jdecl_id(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<jp_id>(b, 0); }
array_ref<param> const & fn_body_jdecl_params(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<array_ref<param>>(b, 1); }
fn_body const & fn_body_jdecl_body(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<fn_body>(b, 2); }
fn_body const & fn_body_jdecl_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::JDecl); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_set_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_set_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<nat>(b, 1); }
arg const & fn_body_set_arg(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<arg>(b, 2); }
fn_body const & fn_body_set_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Set); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_set_tag_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_set_tag_cidx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_set_tag_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SetTag); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_uset_target(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_uset_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<nat>(b, 1); }
var_id const & fn_body_uset_source(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<var_id>(b, 2); }
fn_body const & fn_body_uset_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::USet); return cnstr_get_ref_t<fn_body>(b, 3); }
var_id const & fn_body_sset_target(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_sset_idx(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<nat>(b, 1); }
nat const & fn_body_sset_offset(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<nat>(b, 2); }
var_id const & fn_body_sset_source(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<var_id>(b, 3); }
type fn_body_sset_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_type(b, 4); }
fn_body const & fn_body_sset_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::SSet); return cnstr_get_ref_t<fn_body>(b, 5); }
var_id const & fn_body_inc_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_inc_val(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_inc_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Inc); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_dec_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<var_id>(b, 0); }
nat const & fn_body_dec_val(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<nat>(b, 1); }
fn_body const & fn_body_dec_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Dec); return cnstr_get_ref_t<fn_body>(b, 2); }
var_id const & fn_body_del_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Del); return cnstr_get_ref_t<var_id>(b, 0); }
fn_body const & fn_body_del_cont(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Del); return cnstr_get_ref_t<fn_body>(b, 1); }
var_id const & fn_body_case_var(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_ref_t<var_id>(b, 1); }
type fn_body_case_var_type(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_type(b, 2); }
array_ref<alt_core> const & fn_body_case_alts(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Case); return cnstr_get_ref_t<array_ref<alt_core>>(b, 3); }
arg const & fn_body_ret_arg(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Ret); return cnstr_get_ref_t<arg>(b, 0); }
jp_id const & fn_body_jmp_jp(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Jmp); return cnstr_get_ref_t<jp_id>(b, 0); }
array_ref<arg> const & fn_body_jmp_args(fn_body const & b) { lean_assert(fn_body_tag(b) == fn_body_kind::Jmp); return cnstr_get_ref_t<array_ref<arg>>(b, 1); }

typedef object_ref decl;
enum class decl_kind { Fun, Extern };
decl_kind decl_tag(decl const & a) { return is_scalar(a.raw()) ? static_cast<decl_kind>(unbox(a.raw())) : static_cast<decl_kind>(cnstr_tag(a.raw())); }
fun_id const & decl_fun_id(decl const & b) { return cnstr_get_ref_t<fun_id>(b, 0); }
array_ref<param> const & decl_params(decl const & b) { return cnstr_get_ref_t<array_ref<param>>(b, 1); }
type decl_type(decl const & b) { return cnstr_get_type(b, 2); }
fn_body const & decl_fun_body(decl const & b) {
    if (decl_tag(b) != decl_kind::Fun) {
        throw exception(sstream() << "(interpreter) IR of declaration '" << decl_fun_id(b) << "' not available; this may point to a missing `meta` check in a metaprogram");
    }
    return cnstr_get_ref_t<fn_body>(b, 3);
}
object_ref const & decl_info(decl const & b) { lean_assert(decl_tag(b) == decl_kind::Fun); return cnstr_get_ref_t<object_ref>(b, 4); }
nat const & decl_max_jp(decl const & b) { return cnstr_get_ref_t<nat>(decl_info(b), 1); }
nat const & decl_max_var(decl const & b) { return cnstr_get_ref_t<nat>(decl_info(b), 2); }

/* isMetaRestricted : BaseIO Bool */
extern "C" uint8 lean_is_meta_restricted();
extern "C" uint8 lean_environment_imports_permanent(b_obj_arg env);
extern "C" obj_res lean_environment_imported_modules(b_obj_arg env);

/* The module of a resolved declaration: its module index plus one, zero for the current module. */
typedef size_t decl_mod;

extern "C" object * lean_ir_find_env_decl(b_obj_arg env, b_obj_arg n);
extern "C" object * lean_ir_find_env_decl_in(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
/* Finds `n`, declared in the module named `mod` if that is not anonymous. */
option_ref<object_ref> find_ir_decl(elab_environment const & env, b_obj_arg mod, name const & n) {
    if (is_scalar(mod))
        return option_ref<object_ref>(lean_ir_find_env_decl(env.raw(), n.raw()));
    return option_ref<object_ref>(lean_ir_find_env_decl_in(env.raw(), mod, n.raw()));
}

extern "C" object * lean_ir_find_env_decl_boxed_at(b_obj_arg env, b_obj_arg mod, b_obj_arg n);
option_ref<decl> find_ir_decl_boxed(elab_environment const & env, decl_mod mod, name const & n) {
    return option_ref<decl>(lean_ir_find_env_decl_boxed_at(env.raw(), box(mod), n.raw()));
}

extern "C" double lean_float_of_nat(b_lean_obj_arg a);
extern "C" float lean_float32_of_nat(b_lean_obj_arg a);

static name * g_interpreter_prefer_native = nullptr;
DEBUG_CODE(static name * g_interpreter_step = nullptr;)
DEBUG_CODE(static name * g_interpreter_call = nullptr;)

// constants (lacking native declarations) initialized by `lean_run_init`
// We can assume this variable is never written to and read from in parallel; see `enableInitializersExecution`.
static name_hash_map<object *> * g_init_globals;

// reuse the compiler's name mangling to compute native symbol names
/* getSymbolStem (env : Environment) (fn : Name) :  String */
extern "C" obj_res lean_ir_get_symbol_stem_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
string_ref get_symbol_stem(elab_environment const & env, decl_mod mod, name const & fn) {
    return string_ref(lean_ir_get_symbol_stem_at(env.raw(), box(mod), fn.raw()));
}

extern "C" obj_res lean_mk_mangled_boxed_name(obj_arg str);

string_ref mk_mangled_boxed_name(string_ref const & str) {
    return string_ref(lean_mk_mangled_boxed_name(str.to_obj_arg()));
}

extern "C" object * lean_ir_format_fn_body_head(object * b);
std::string format_fn_body_head(fn_body const & b) {
    object_ref s(lean_ir_format_fn_body_head(b.to_obj_arg()));
    return string_to_std(s.raw());
}

static bool type_is_scalar(type t) {
    return t != type::Object && t != type::Tagged && t != type::TObject && t != type::Irrelevant
            && t != type::Void;
}

extern "C" object* lean_ir_get_regular_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_regular_init_fn_name_for(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_regular_init_fn_name_at(env.raw(), box(mod), n.raw()));
}

extern "C" object* lean_ir_get_init_fn_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
bool has_init_attribute(elab_environment const & env, decl_mod mod, name const & n) {
    return static_cast<bool>(to_optional<name>(lean_ir_get_init_fn_name_at(env.raw(), box(mod), n.raw())));
}

extern "C" object* lean_ir_get_sorry_dep_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_sorry_dep_at(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_sorry_dep_at(env.raw(), box(mod), n.raw()));
}

extern "C" object* lean_ir_get_export_name_at(b_obj_arg env, b_obj_arg mod, b_obj_arg fn);
optional<name> get_export_name_for(elab_environment const & env, decl_mod mod, name const & n) {
    return to_optional<name>(lean_ir_get_export_name_at(env.raw(), box(mod), n.raw()));
}

/** \brief Value stored in an interpreter variable slot */
union value {
    // NOTE: the IR type system guarantees that we always access the active union member
    uint64   m_num; // big enough for any unboxed integral type
    static_assert(sizeof(size_t) <= sizeof(uint64), "uint64 should be the largest unboxed type"); // NOLINT
    double   m_float;
    float    m_float32;
    object * m_obj;

    value() {}
    // too convenient to make explicit
    value(uint64 num): m_num(num) {}
    value(object * o): m_obj(o) {}

    // would overlap with `value(uint64)` as a constructor
    static value from_float(double f) {
        value v;
        v.m_float = f;
        return v;
    }

    static value from_float32(float f) {
        value v;
        v.m_float32 = f;
        return v;
    }
};

object * box_t(value v, type t) {
    switch (t) {
    case type::Float:   return box_float(v.m_float);
    case type::Float32: return box_float32(v.m_float32);
    case type::UInt8:   return box(v.m_num);
    case type::UInt16:  return box(v.m_num);
    case type::UInt32:  return box_uint32(v.m_num);
    case type::UInt64:  return box_uint64(v.m_num);
    case type::USize:   return box_size_t(v.m_num);
    case type::Object:
    case type::Tagged:
    case type::TObject:
    case type::Irrelevant:
    case type::Void:
        return v.m_obj;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

value unbox_t(object * o, type t) {
    switch (t) {
    case type::Float:   return value::from_float(unbox_float(o));
    case type::Float32: return value::from_float32(unbox_float32(o));
    case type::UInt8:   return unbox(o);
    case type::UInt16:  return unbox(o);
    case type::UInt32:  return unbox_uint32(o);
    case type::UInt64:  return unbox_uint64(o);
    case type::USize:   return unbox_size_t(o);
    case type::Irrelevant:
    case type::Void:
    case type::Object:
    case type::Tagged:
    case type::TObject:
        break;
    case type::Struct:
    case type::Union:
        throw exception("not implemented yet");
    }
    lean_unreachable();
}

/** \pre Very simple debug output of arbitrary values, should be extended. */
void print_value(tout & ios, value const & v, type t) {
    if (t == type::Float) {
        ios << v.m_float;
    } else if (t == type::Float32) {
        ios << v.m_float32;
    } else if (type_is_scalar(t)) {
        ios << v.m_num;
    } else {
        if (is_scalar(v.m_obj)) {
            ios << unbox(v.m_obj);
        } else if (v.m_obj == nullptr) {
            ios << "0x0"; // confusingly printed as "0" by the default operator<<
        } else {
            // merely following the trace of object addresses is surprisingly helpful for debugging
            ios << v.m_obj;
        }
    }
}

void print_value(tout const & ios, value const & v, type t) {
  return print_value(const_cast<tout &>(ios), v, t);
}

void * lookup_symbol_in_cur_exe(char const * sym) {
#ifdef LEAN_WINDOWS
    std::vector<HMODULE> hmods(128);
    DWORD bytes_needed;
    lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    unsigned num_mods = bytes_needed / sizeof(HMODULE);
    if (num_mods > hmods.size()) {
        hmods.resize(num_mods);
        lean_always_assert(EnumProcessModules(GetCurrentProcess(), &hmods[0], hmods.size() * sizeof(HMODULE), &bytes_needed));
    } else {
        hmods.resize(num_mods);
    }
    for (HMODULE hmod : hmods) {
        void * addr = reinterpret_cast<void *>(GetProcAddress(hmod, sym));
        if (addr) {
            return addr;
        }
    }
    return nullptr;
#else
    return dlsym(RTLD_DEFAULT, sym);
#endif
}

class interpreter;
LEAN_THREAD_PTR(interpreter, g_interpreter);

/* Evaluate common `extern` primitives directly using their native implementations
   to avoid setting up a frame and calling a boxed wrapper. */
enum class prim_kind : uint8_t {
    none,
    usize_add, usize_sub, usize_mul, usize_div, usize_mod, usize_land, usize_lor, usize_xor,
    usize_shift_left, usize_shift_right, usize_dec_eq, usize_dec_lt, usize_dec_le,
    usize_of_nat, usize_to_nat, usize_to_uint64,
    uint64_add, uint64_sub, uint64_mul, uint64_div, uint64_mod, uint64_land, uint64_lor, uint64_xor,
    uint64_shift_left, uint64_shift_right, uint64_dec_eq, uint64_dec_lt, uint64_dec_le,
    uint64_to_usize,
    array_uget, array_uget_borrowed, array_uset, array_usize, array_size,
    array_ensure_exclusive, array_set_exclusive_no_dec, array_uset_exclusive_no_dec,
    nat_add, nat_sub, nat_mul, nat_dec_lt, nat_dec_le, nat_dec_eq, nat_div, nat_mod,
    string_dec_eq, string_utf8_byte_size, uint32_dec_eq
};

static constexpr struct { char const * m_prefix; char const * m_fn; prim_kind m_kind; } g_prims[] = {
    {"USize", "add", prim_kind::usize_add},
    {"USize", "sub", prim_kind::usize_sub},
    {"USize", "mul", prim_kind::usize_mul},
    {"USize", "div", prim_kind::usize_div},
    {"USize", "mod", prim_kind::usize_mod},
    {"USize", "land", prim_kind::usize_land},
    {"USize", "lor", prim_kind::usize_lor},
    {"USize", "xor", prim_kind::usize_xor},
    {"USize", "shiftLeft", prim_kind::usize_shift_left},
    {"USize", "shiftRight", prim_kind::usize_shift_right},
    {"USize", "decEq", prim_kind::usize_dec_eq},
    {"USize", "decLt", prim_kind::usize_dec_lt},
    {"USize", "decLe", prim_kind::usize_dec_le},
    {"USize", "ofNat", prim_kind::usize_of_nat},
    {"USize", "toNat", prim_kind::usize_to_nat},
    {"USize", "toUInt64", prim_kind::usize_to_uint64},
    {"UInt64", "add", prim_kind::uint64_add},
    {"UInt64", "sub", prim_kind::uint64_sub},
    {"UInt64", "mul", prim_kind::uint64_mul},
    {"UInt64", "div", prim_kind::uint64_div},
    {"UInt64", "mod", prim_kind::uint64_mod},
    {"UInt64", "land", prim_kind::uint64_land},
    {"UInt64", "lor", prim_kind::uint64_lor},
    {"UInt64", "xor", prim_kind::uint64_xor},
    {"UInt64", "shiftLeft", prim_kind::uint64_shift_left},
    {"UInt64", "shiftRight", prim_kind::uint64_shift_right},
    {"UInt64", "decEq", prim_kind::uint64_dec_eq},
    {"UInt64", "decLt", prim_kind::uint64_dec_lt},
    {"UInt64", "decLe", prim_kind::uint64_dec_le},
    {"UInt64", "toUSize", prim_kind::uint64_to_usize},
    {"Array", "uget", prim_kind::array_uget},
    {"Array", "ugetBorrowed", prim_kind::array_uget_borrowed},
    {"Array", "uset", prim_kind::array_uset},
    {"Array", "usize", prim_kind::array_usize},
    {"Array", "ensureExclusive", prim_kind::array_ensure_exclusive},
    {"Array", "setExclusiveNoDec", prim_kind::array_set_exclusive_no_dec},
    {"Array", "usetExclusiveNoDec", prim_kind::array_uset_exclusive_no_dec},
    {"Array", "size", prim_kind::array_size},
    {"Nat", "add", prim_kind::nat_add},
    {"Nat", "sub", prim_kind::nat_sub},
    {"Nat", "mul", prim_kind::nat_mul},
    {"Nat", "decLt", prim_kind::nat_dec_lt},
    {"Nat", "decLe", prim_kind::nat_dec_le},
    {"Nat", "decEq", prim_kind::nat_dec_eq},
    {"Nat", "beq", prim_kind::nat_dec_eq},
    {"Nat", "ble", prim_kind::nat_dec_le},
    {"Nat", "div", prim_kind::nat_div},
    {"Nat", "mod", prim_kind::nat_mod},
    {"String", "decEq", prim_kind::string_dec_eq},
    {"String", "utf8ByteSize", prim_kind::string_utf8_byte_size},
    {"UInt32", "decEq", prim_kind::uint32_dec_eq}
};

static prim_kind find_prim(name const & fn) {
    if (!fn.is_string() || !fn.get_prefix().is_string() || !fn.get_prefix().is_atomic())
        return prim_kind::none;
    char const * prefix = fn.get_prefix().get_string().data();
    char const * s = fn.get_string().data();
    for (auto const & p : g_prims)
        if (strcmp(p.m_prefix, prefix) == 0 && strcmp(p.m_fn, s) == 0)
            return p.m_kind;
    return prim_kind::none;
}

struct native_symbol_cache_entry {
    // symbol address; `nullptr` if function does not have native code
    void * m_addr;
    // true iff we chose the boxed version of a function where the IR uses the unboxed version
    bool m_boxed;
    prim_kind m_prim = prim_kind::none;
};

// Only permanent imported declarations can serve as keys across threads.
lean::unordered_map<object *, native_symbol_cache_entry> * g_native_symbol_cache;
// Imported modules without native code, recorded by `runInitAttrs` and reset when a dynamic library
// is loaded; guarded by the same mutex.
name_hash_map<bool> * g_non_native_modules;
std::shared_mutex * g_native_symbol_cache_mutex;

/* getModuleNameAt (env : Environment) (m : Nat) : Name */
extern "C" obj_res lean_ir_get_module_name_at(b_obj_arg env, b_obj_arg mod);

/* markNonNativeModule (mod : @& Name) : BaseIO Unit */
extern "C" LEAN_EXPORT obj_res lean_mark_non_native_module(b_obj_arg mod) {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->insert({TO_REF(name, mod), true});
    return box(0);
}

void reset_non_native_modules() {
    std::unique_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
    g_non_native_modules->clear();
}

struct param_meta {
    type m_type;
    bool m_borrow;
    bool m_scalar;
};

struct ccode;

struct code_entry {
    std::unique_ptr<ccode> m_code;
    unsigned m_calls = 0;
    bool m_tried = false;
};

struct symbol_cache_entry {
    decl m_decl;
    decl_mod m_mod = 0;
    native_symbol_cache_entry m_native;
    // A cached lakefile has persistent local IR, but different lakefiles reuse the same declaration names.
    bool m_shareable = false;
    type m_ret_type = type::Object;
    std::vector<param_meta> m_params;
    code_entry m_compiled;
};

// Compiled IR resolves variable offsets, join points and literals eagerly, and callees lazily.
enum class ck : uint8_t {
    Ctor, ConstBox, Reset, Reuse, Proj, UProj, SProj, Fap, FapSelfTail, Const, Pap, Ap, Box, Unbox,
    LitObj, LitNum, IsShared, IsTagged,
    Set, SetTag, USet, SSet, Inc, Dec, Del, Case, Ret, Jmp, JDecl, Unreachable
};

static constexpr uint32_t IRRELEVANT_ARG = UINT32_MAX;

struct cnode;
struct cjp {
    std::vector<uint32_t> m_params;
    cnode * m_body = nullptr;
};

struct ccase_alt {
    bool m_default;
    uint32_t m_tag;
    cnode * m_body;
};

struct cnode {
    ck m_kind = ck::Unreachable;
    type m_ty = type::Object;
    bool m_flag = false;
    uint32_t m_dst = 0;
    uint32_t m_a = 0, m_b = 0, m_c = 0;
    uint32_t m_nargs = 0;
    uint32_t * m_args = nullptr;
    object * m_obj = nullptr;
    value m_lit;
    name m_fn;
    name m_mod;
    mutable symbol_cache_entry * m_sym = nullptr;
    cnode * m_next = nullptr;
    ccase_alt * m_alts = nullptr;
    uint32_t m_nalts = 0;
    cjp * m_jp = nullptr;
};

struct ccode {
    name m_fn;
    uint32_t m_frame_size = 0;
    cnode * m_entry = nullptr;
    std::deque<cnode> m_nodes;
    std::deque<cjp> m_jps;
    std::deque<std::vector<uint32_t>> m_arrays;
    std::deque<std::vector<ccase_alt>> m_alt_arrays;
};

class ir_compiler {
    ccode & m_c;
    std::unordered_map<size_t, cjp *> m_jps;
    uint32_t m_max_var = 0;

    uint32_t var_idx(var_id const & x) {
        size_t v = x.get_small_value();
        if (v == 0) throw exception("invalid variable index");
        if (v > m_max_var) m_max_var = v;
        return v - 1;
    }
    uint32_t arg_idx(arg const & a) { return arg_is_irrelevant(a) ? IRRELEVANT_ARG : var_idx(arg_var_id(a)); }
    uint32_t * mk_args(array_ref<arg> const & as) {
        m_c.m_arrays.emplace_back();
        std::vector<uint32_t> & v = m_c.m_arrays.back();
        for (arg const & a : as) v.push_back(arg_idx(a));
        return v.data();
    }
    cnode * mk(ck k) {
        m_c.m_nodes.emplace_back();
        cnode * n = &m_c.m_nodes.back();
        n->m_kind = k;
        return n;
    }

    void ctor_fields(ctor_info const & i, cnode * n) {
        n->m_a = ctor_info_tag(i).get_small_value();
        n->m_b = ctor_info_size(i).get_small_value();
        size_t usize = ctor_info_usize(i).get_small_value();
        size_t ssize = ctor_info_ssize(i).get_small_value();
        n->m_c = usize * sizeof(void *) + ssize;
        n->m_flag = (n->m_b == 0 && usize == 0 && ssize == 0);
    }

    cnode * compile_expr(expr const & e, type t, var_id const & dst) {
        cnode * n = nullptr;
        switch (expr_tag(e)) {
        case expr_kind::Ctor: {
            ctor_info const & i = expr_ctor_info(e);
            n = mk(ck::Ctor);
            ctor_fields(i, n);
            if (n->m_flag) {
                n->m_kind = ck::ConstBox;
                n->m_lit = value(box(n->m_a));
            } else {
                n->m_nargs = expr_ctor_args(e).size();
                n->m_args = mk_args(expr_ctor_args(e));
            }
            break;
        }
        case expr_kind::Reset:
            n = mk(ck::Reset);
            n->m_a = var_idx(expr_reset_obj(e));
            n->m_b = expr_reset_num_objs(e).get_small_value();
            break;
        case expr_kind::Reuse: {
            n = mk(ck::Reuse);
            n->m_dst = 0;
            ctor_fields(expr_reuse_ctor(e), n);
            // `m_a` (tag), `m_b` (objects) and `m_c` (scalar bytes) describe the fallback allocation
            n->m_lit = value(static_cast<uint64>(var_idx(expr_reuse_obj(e))));
            n->m_ty = t;
            n->m_nargs = expr_reuse_args(e).size();
            n->m_args = mk_args(expr_reuse_args(e));
            n->m_obj = reinterpret_cast<object *>(static_cast<uintptr_t>(expr_reuse_update_header(e) ? 1 : 0));
            break;
        }
        case expr_kind::Proj:
            n = mk(ck::Proj);
            n->m_a = var_idx(expr_proj_obj(e));
            n->m_b = expr_proj_idx(e).get_small_value();
            break;
        case expr_kind::UProj:
            n = mk(ck::UProj);
            n->m_a = var_idx(expr_uproj_obj(e));
            n->m_b = expr_uproj_idx(e).get_small_value();
            break;
        case expr_kind::SProj: {
            n = mk(ck::SProj);
            n->m_a = var_idx(expr_sproj_obj(e));
            n->m_b = expr_sproj_idx(e).get_small_value() * sizeof(void *) +
                     expr_sproj_offset(e).get_small_value();
            switch (t) {
            case type::Float: case type::Float32: case type::UInt8: case type::UInt16:
            case type::UInt32: case type::UInt64:
                break;
            default:
                throw exception("invalid instruction");
            }
            break;
        }
        case expr_kind::FAp:
            if (expr_fap_args(e).size()) {
                n = mk(ck::Fap);
                n->m_nargs = expr_fap_args(e).size();
                n->m_args = mk_args(expr_fap_args(e));
            } else {
                n = mk(ck::Const);
            }
            n->m_fn = expr_fap_fun(e);
            n->m_mod = cnstr_get_ref_t<name>(e, 2);
            break;
        case expr_kind::PAp:
            n = mk(ck::Pap);
            n->m_fn = expr_pap_fun(e);
            n->m_mod = cnstr_get_ref_t<name>(e, 2);
            n->m_nargs = expr_pap_args(e).size();
            n->m_args = mk_args(expr_pap_args(e));
            break;
        case expr_kind::Ap:
            n = mk(ck::Ap);
            n->m_a = var_idx(expr_ap_fun(e));
            n->m_nargs = expr_ap_args(e).size();
            n->m_args = mk_args(expr_ap_args(e));
            break;
        case expr_kind::Box:
            n = mk(ck::Box);
            n->m_a = var_idx(expr_box_obj(e));
            n->m_ty = expr_box_type(e);
            break;
        case expr_kind::Unbox:
            n = mk(ck::Unbox);
            n->m_a = var_idx(expr_unbox_obj(e));
            break;
        case expr_kind::Lit: {
            lit_val const & l = expr_lit_val(e);
            switch (lit_val_tag(l)) {
            case lit_val_kind::Num: {
                nat const & num = lit_val_num(l);
                n = mk(ck::LitNum);
                switch (t) {
                case type::Float:
                    n->m_lit = value::from_float(lean_float_of_nat(num.raw()));
                    break;
                case type::Float32:
                    n->m_lit = value::from_float32(lean_float32_of_nat(num.raw()));
                    break;
                case type::UInt8: case type::UInt16: case type::UInt32: case type::USize:
                    n->m_lit = value(static_cast<uint64>(lean_usize_of_nat(num.raw())));
                    break;
                case type::UInt64:
                    n->m_lit = value(static_cast<uint64>(lean_uint64_of_nat(num.raw())));
                    break;
                case type::Object: case type::Tagged: case type::TObject:
                    n->m_kind = ck::LitObj;
                    n->m_obj = num.raw();
                    break;
                default:
                    throw exception("invalid instruction");
                }
                break;
            }
            case lit_val_kind::Str:
                n = mk(ck::LitObj);
                n->m_obj = lit_val_str(l).raw();
                break;
            case lit_val_kind::ByteArray:
                n = mk(ck::LitObj);
                n->m_obj = lit_val_byte_array(l).raw();
                break;
            case lit_val_kind::Float:
                n = mk(ck::LitNum);
                n->m_lit = value::from_float(lean_float_of_bits(lit_val_float_bits(l)));
                break;
            case lit_val_kind::Float32:
                n = mk(ck::LitNum);
                n->m_lit = value::from_float32(lean_float32_of_bits(lit_val_float32_bits(l)));
                break;
            }
            break;
        }
        case expr_kind::IsShared:
            n = mk(ck::IsShared);
            n->m_a = var_idx(expr_is_shared_obj(e));
            break;
        case expr_kind::IsTaggedPtr:
            n = mk(ck::IsTagged);
            n->m_a = var_idx(expr_is_tagged_ptr_obj(e));
            break;
        default:
            throw exception("unexpected instruction kind");
        }
        n->m_dst = var_idx(dst);
        if (n->m_kind != ck::Reuse && n->m_kind != ck::Box) n->m_ty = t;
        return n;
    }

    cnode * compile_body(fn_body const & b0) {
        cnode * head = nullptr;
        cnode * tail = nullptr;
        auto append = [&](cnode * n) {
            if (tail) tail->m_next = n; else head = n;
            tail = n;
        };
        fn_body const * b = &b0;
        while (true) {
            switch (fn_body_tag(*b)) {
            case fn_body_kind::VDecl: {
                expr const & e = fn_body_vdecl_expr(*b);
                fn_body const & cont = fn_body_vdecl_cont(*b);
                type t = fn_body_vdecl_type(*b);
                if (expr_tag(e) == expr_kind::FAp &&
                    fn_body_tag(cont) == fn_body_kind::Ret && !arg_is_irrelevant(fn_body_ret_arg(cont)) &&
                    arg_var_id(fn_body_ret_arg(cont)) == fn_body_vdecl_var(*b) && expr_fap_fun(e) == m_c.m_fn) {
                    cnode * n = mk(ck::FapSelfTail);
                    n->m_nargs = expr_fap_args(e).size();
                    n->m_args = mk_args(expr_fap_args(e));
                    append(n);
                    return head;
                }
                append(compile_expr(e, t, fn_body_vdecl_var(*b)));
                b = &cont;
                break;
            }
            case fn_body_kind::JDecl: {
                size_t id = fn_body_jdecl_id(*b).get_small_value();
                m_c.m_jps.emplace_back();
                cjp * jp = &m_c.m_jps.back();
                for (param const & p : fn_body_jdecl_params(*b)) jp->m_params.push_back(var_idx(param_var(p)));
                m_jps[id] = jp;
                jp->m_body = compile_body(fn_body_jdecl_body(*b));
                append(mk(ck::JDecl));
                b = &fn_body_jdecl_cont(*b);
                break;
            }
            case fn_body_kind::Set: {
                cnode * n = mk(ck::Set);
                n->m_a = var_idx(fn_body_set_var(*b));
                n->m_b = fn_body_set_idx(*b).get_small_value();
                n->m_c = arg_idx(fn_body_set_arg(*b));
                append(n);
                b = &fn_body_set_cont(*b);
                break;
            }
            case fn_body_kind::SetTag: {
                cnode * n = mk(ck::SetTag);
                n->m_a = var_idx(fn_body_set_tag_var(*b));
                n->m_b = fn_body_set_tag_cidx(*b).get_small_value();
                append(n);
                b = &fn_body_set_tag_cont(*b);
                break;
            }
            case fn_body_kind::USet: {
                cnode * n = mk(ck::USet);
                n->m_a = var_idx(fn_body_uset_target(*b));
                n->m_b = fn_body_uset_idx(*b).get_small_value();
                n->m_c = var_idx(fn_body_uset_source(*b));
                append(n);
                b = &fn_body_uset_cont(*b);
                break;
            }
            case fn_body_kind::SSet: {
                cnode * n = mk(ck::SSet);
                n->m_a = var_idx(fn_body_sset_target(*b));
                n->m_b = fn_body_sset_idx(*b).get_small_value() * sizeof(void *) +
                         fn_body_sset_offset(*b).get_small_value();
                n->m_c = var_idx(fn_body_sset_source(*b));
                n->m_ty = fn_body_sset_type(*b);
                switch (n->m_ty) {
                case type::Float: case type::Float32: case type::UInt8: case type::UInt16:
                case type::UInt32: case type::UInt64:
                    break;
                default:
                    throw exception("invalid instruction");
                }
                append(n);
                b = &fn_body_sset_cont(*b);
                break;
            }
            case fn_body_kind::Inc: {
                cnode * n = mk(ck::Inc);
                n->m_a = var_idx(fn_body_inc_var(*b));
                n->m_b = fn_body_inc_val(*b).get_small_value();
                append(n);
                b = &fn_body_inc_cont(*b);
                break;
            }
            case fn_body_kind::Dec: {
                cnode * n = mk(ck::Dec);
                n->m_a = var_idx(fn_body_dec_var(*b));
                n->m_b = fn_body_dec_val(*b).get_small_value();
                append(n);
                b = &fn_body_dec_cont(*b);
                break;
            }
            case fn_body_kind::Del: {
                cnode * n = mk(ck::Del);
                n->m_a = var_idx(fn_body_del_var(*b));
                append(n);
                b = &fn_body_del_cont(*b);
                break;
            }
            case fn_body_kind::Case: {
                cnode * n = mk(ck::Case);
                n->m_a = var_idx(fn_body_case_var(*b));
                n->m_flag = type_is_scalar(fn_body_case_var_type(*b));
                array_ref<alt_core> const & alts = fn_body_case_alts(*b);
                m_c.m_alt_arrays.emplace_back();
                std::vector<ccase_alt> & v = m_c.m_alt_arrays.back();
                for (alt_core const & a : alts) {
                    switch (alt_core_tag(a)) {
                    case alt_core_kind::Ctor:
                        v.push_back({false, static_cast<uint32_t>(ctor_info_tag(alt_core_ctor_info(a)).get_small_value()),
                                     compile_body(alt_core_ctor_cont(a))});
                        break;
                    case alt_core_kind::Default:
                        v.push_back({true, 0, compile_body(alt_core_default_cont(a))});
                        break;
                    }
                }
                n->m_alts = v.data();
                n->m_nalts = v.size();
                append(n);
                return head;
            }
            case fn_body_kind::Ret: {
                cnode * n = mk(ck::Ret);
                n->m_a = arg_idx(fn_body_ret_arg(*b));
                append(n);
                return head;
            }
            case fn_body_kind::Jmp: {
                cnode * n = mk(ck::Jmp);
                auto it = m_jps.find(fn_body_jmp_jp(*b).get_small_value());
                if (it == m_jps.end()) throw exception("unknown join point");
                n->m_jp = it->second;
                n->m_nargs = fn_body_jmp_args(*b).size();
                n->m_args = mk_args(fn_body_jmp_args(*b));
                if (n->m_nargs != n->m_jp->m_params.size()) throw exception("invalid join point arity");
                append(n);
                return head;
            }
            case fn_body_kind::Unreachable:
                append(mk(ck::Unreachable));
                return head;
            default:
                throw exception("unexpected body kind");
            }
        }
    }

public:
    explicit ir_compiler(ccode & c) : m_c(c) {}

    void compile(decl const & d) {
        array_ref<param> const & params = decl_params(d);
        // The interpreter's calling convention stores parameter `i` at frame offset `i`.
        for (size_t i = 0; i < params.size(); i++) {
            if (param_var(params[i]).get_small_value() != i + 1) throw exception("unexpected parameter numbering");
            var_idx(param_var(params[i]));
        }
        m_c.m_entry = compile_body(decl_fun_body(d));
        m_c.m_frame_size = m_max_var;
    }
};

static bool g_ir_compile_enabled = true;
static unsigned g_ir_compile_threshold = 1;

static inline bool is_persistent_object(object * o) {
    return !is_scalar(o) && lean_is_persistent(o);
}

// IR manages reference counts explicitly. Popping a frame only moves the stack top.
template<typename T>
class slot_stack {
    std::vector<T> m_slots;
    size_t m_top = 0;
public:
    size_t size() const { return m_top; }
    T * data() { return m_slots.data(); }
    T & operator[](size_t i) {
        lean_assert(i < m_top);
        return m_slots[i];
    }
    void resize(size_t n) {
        if (n > m_slots.size()) m_slots.resize(n);
        m_top = n;
    }
    void shrink(size_t n) {
        lean_assert(n <= m_top);
        m_top = n;
    }
};

class interpreter {
    slot_stack<value> m_arg_stack;
    slot_stack<fn_body const *> m_jp_stack;
    struct frame {
        // The symbol cache or the calling closure stub owns the declaration throughout the call.
        name const & m_fn;
        // base pointers into the stack above
        size_t m_arg_bp;
        size_t m_jp_bp;

        frame(name const & mFn, size_t mArgBp, size_t mJpBp) : m_fn(mFn), m_arg_bp(mArgBp), m_jp_bp(mJpBp) {}
    };
    std::vector<frame> m_call_stack;
    elab_environment const & m_env;
    options const & m_opts;
    // if `false`, use IR code where possible
    bool m_prefer_native;
    struct constant_cache_entry {
      bool m_is_scalar;
      value m_val;
    };
    // Commands can change the local environment without changing the imported declarations.
    struct import_cache {
        object_ref m_modules;
        lean::unordered_map<object *, symbol_cache_entry> m_symbols;
        explicit import_cache(object_ref modules) : m_modules(std::move(modules)) {}
    };
    // Both symbol maps keep their entries at stable addresses for the life of this cache.
    struct symbol_ptr_cache_entry {
        lean_object * m_key = nullptr;
        lean_object * m_module = nullptr;
        symbol_cache_entry * m_val = nullptr;
    };
    static constexpr size_t symbol_ptr_cache_size = 1024;
    /*
    A thread can retain one set of caches between calls to an interpreted closure.
    A new interpreter takes ownership of that set only if the environment object and
    `m_prefer_native` match. Only compiled imports can outlive a change to the local environment.

    Cache entries can point into imported .olean regions. For example, `withImportModules` unmaps
    those regions when its callback returns, even if a cache still holds a reference to the
    environment. Only environments with permanent imports may leave caches in the thread-local
    cache or use the global native symbol cache.

    Releasing cached values can run Lean code synchronously. `leave_caches` stores the incoming
    caches before releasing the old ones. At thread exit the finalizer prevents callbacks from
    retaining new caches.
    */
    struct caches {
        object * m_env; // owned to prevent address reuse
        bool m_prefer_native;
        bool m_can_retain;
        // caches values of nullary functions ("constants")
        name_hash_map<constant_cache_entry> m_constant_cache;
        std::shared_ptr<import_cache> m_imports;
        name_hash_map<symbol_cache_entry> m_symbol_cache;
        lean::unordered_map<object *, code_entry> m_stub_code;
        // allocated on the first persistent lookup
        std::unique_ptr<symbol_ptr_cache_entry[]> m_symbol_ptr_cache;
        /* Keep reusable caches reachable from a global root for leak checkers. */
        caches * m_prev = nullptr;
        caches * m_next = nullptr;
        caches(object * env, bool prefer_native);
        void unlink();
        ~caches() {
            if (m_can_retain) unlink();
            for (auto & it : m_constant_cache)
                if (!it.second.m_is_scalar)
                    dec(it.second.m_val.m_obj);
            dec(m_env);
        }
    };
    static caches * g_all_caches;
    static std::mutex & all_caches_mutex();
    static caches * take_caches(object * env, bool prefer_native);
    static void leave_caches(caches * c);
    static caches *& left_caches();
    std::unique_ptr<caches> m_caches;
    name_hash_map<constant_cache_entry> & m_constant_cache;
    name_hash_map<symbol_cache_entry> & m_symbol_cache;
    std::unique_ptr<symbol_ptr_cache_entry[]> & m_symbol_ptr_cache;

    /** \brief Get current stack frame */
    inline frame & get_frame() {
        return m_call_stack.back();
    }

    /** \brief Get reference to stack slot of IR variable */
    inline value & var(var_id const & v) {
        // variables are 1-indexed
        size_t i = get_frame().m_arg_bp + v.get_small_value() - 1;
        return m_arg_stack[i];
    }

    /** \brief Get reference to stack slot of a join point */
    inline fn_body const * & get_jp(jp_id const & j) {
        // join points are 1-indexed
        size_t i = get_frame().m_jp_bp + j.get_small_value() - 1;
        return m_jp_stack[i];
    }

public:
    template<class T, class F>
    static inline T with_interpreter(elab_environment const & env, options const & opts, name const & fn, F && f) {
        if (g_interpreter && is_eqp(g_interpreter->m_env, env) && is_eqp(g_interpreter->m_opts, opts)) {
            return f(*g_interpreter);
        } else {
            // We changed threads or the closure was stored and called in a different context.
            time_task t("interpretation", opts, fn);
            scope_trace_env scope_trace(env, opts);
            // the caches contain data from the Environment, so we cannot reuse them when changing it
            interpreter interp(env, opts);
            flet<interpreter *> fl(g_interpreter, &interp);
            return f(interp);
        }
    }

private:
    value eval_arg(arg const & a) {
        // an "irrelevant" argument is type- or proof-erased; we can use an arbitrary value for it
        return arg_is_irrelevant(a) ? box(0) : var(arg_var_id(a));
    }

    void push_args(array_ref<arg> const & args) {
        size_t start = m_arg_stack.size();
        m_arg_stack.resize(start + args.size());
        for (size_t i = 0; i < args.size(); i++)
            m_arg_stack[start + i] = eval_arg(args[i]);
    }

    /** \brief Allocate constructor object with given tag and arguments */
    object * alloc_ctor(ctor_info const & i, array_ref<arg> const & args) {
        size_t tag = ctor_info_tag(i).get_small_value();
        // number of boxed object fields
        size_t size = ctor_info_size(i).get_small_value();
        // number of unboxed USize fields (whose byte size the IR is ignorant of)
        size_t usize = ctor_info_usize(i).get_small_value();
        // byte size of all other unboxed fields
        size_t ssize = ctor_info_ssize(i).get_small_value();
        if (size == 0 && usize == 0 && ssize == 0) {
            // a constructor without data is optimized to a tagged pointer
            return box(tag);
        } else {
            object *o = alloc_cnstr(tag, size, usize * sizeof(void *) + ssize);
            for (size_t i = 0; i < args.size(); i++) {
                cnstr_set(o, i, eval_arg(args[i]).m_obj);
            }
            return o;
        }
    }

    /** \brief Return closure pointing to interpreter stub taking interpreter data, declaration to be called, and partially
        applied arguments. */
    object * mk_stub_closure(decl const & d, unsigned n, object ** args) {
        unsigned cls_size = 3 + decl_params(d).size();
        object * cls = alloc_closure(get_stub(cls_size), cls_size, 3 + n);
        closure_set(cls, 0, m_env.to_obj_arg());
        closure_set(cls, 1, m_opts.to_obj_arg());
        closure_set(cls, 2, d.to_obj_arg());
        for (unsigned i = 0; i < n ; i++)
            closure_set(cls, 3 + i, args[i]);
        return cls;
    }

    value eval_expr(expr const & e, type t) {
        switch (expr_tag(e)) {
            case expr_kind::Ctor:
                return value { alloc_ctor(expr_ctor_info(e), expr_ctor_args(e)) };
            case expr_kind::Reset: { // release fields if unique reference in preparation for `Reuse` below
                object * o = var(expr_reset_obj(e)).m_obj;
                if (is_exclusive(o)) {
                    for (size_t i = 0; i < expr_reset_num_objs(e).get_small_value(); i++) {
                        cnstr_release(o, i);
                    }
                    return o;
                } else {
                    dec_ref(o);
                    return box(0);
                }
            }
            case expr_kind::Reuse: { // reuse dead allocation if possible
                object * o = var(expr_reuse_obj(e)).m_obj;
                // check if `Reset` above had a unique reference it consumed
                if (is_scalar(o)) {
                    // fall back to regular allocation
                    return alloc_ctor(expr_reuse_ctor(e), expr_reuse_args(e));
                } else {
                    // create new constructor object in-place
                    if (expr_reuse_update_header(e)) {
                        cnstr_set_tag(o, ctor_info_tag(expr_reuse_ctor(e)).get_small_value());
                    }
                    for (size_t i = 0; i < expr_reuse_args(e).size(); i++) {
                        cnstr_set(o, i, eval_arg(expr_reuse_args(e)[i]).m_obj);
                    }
                    return o;
                }
            }
            case expr_kind::Proj: // object field access
                return cnstr_get(var(expr_proj_obj(e)).m_obj, expr_proj_idx(e).get_small_value());
            case expr_kind::UProj: // USize field access
                return cnstr_get_usize(var(expr_uproj_obj(e)).m_obj, expr_uproj_idx(e).get_small_value());
            case expr_kind::SProj: { // other unboxed field access
                size_t offset = expr_sproj_idx(e).get_small_value() * sizeof(void *) +
                                expr_sproj_offset(e).get_small_value();
                object * o = var(expr_sproj_obj(e)).m_obj;
                switch (t) {
                    case type::Float: return value::from_float(cnstr_get_float(o, offset));
                    case type::Float32: return value::from_float32(cnstr_get_float32(o, offset));
                    case type::UInt8: return cnstr_get_uint8(o, offset);
                    case type::UInt16: return cnstr_get_uint16(o, offset);
                    case type::UInt32: return cnstr_get_uint32(o, offset);
                    case type::UInt64: return cnstr_get_uint64(o, offset);
                    case type::USize:
                    case type::Irrelevant:
                    case type::Void:
                    case type::Object:
                    case type::Tagged:
                    case type::TObject:
                    case type::Struct:
                    case type::Union:
                        break;
                }
                throw exception("invalid instruction");
            }
            case expr_kind::FAp: { // satured ("full") application of top-level function
                if (expr_fap_args(e).size()) {
                    return call(expr_fap_fun(e), expr_app_mod(e), expr_fap_args(e));
                } else {
                    // nullary function ("constant")
                    return load(expr_fap_fun(e), expr_app_mod(e), t);
                }
            }
            case expr_kind::PAp: { // unsatured (partial) application of top-level function
                symbol_cache_entry & sym = lookup_symbol_ref(expr_pap_fun(e), expr_app_mod(e));
                if (sym.m_native.m_addr) {
                    // point closure directly at native symbol
                    object * cls = alloc_closure(sym.m_native.m_addr, decl_params(sym.m_decl).size(), expr_pap_args(e).size());
                    for (unsigned i = 0; i < expr_pap_args(e).size(); i++) {
                        closure_set(cls, i, eval_arg(expr_pap_args(e)[i]).m_obj);
                    }
                    return cls;
                } else {
                    // point closure at interpreter stub
                    object ** args = static_cast<object **>(LEAN_ALLOCA(expr_pap_args(e).size() * sizeof(object *))); // NOLINT
                    for (size_t i = 0; i < expr_pap_args(e).size(); i++) {
                        args[i] = eval_arg(expr_pap_args(e)[i]).m_obj;
                    }
                    return mk_stub_closure(sym.m_decl, expr_pap_args(e).size(), args);
                }
            }
            case expr_kind::Ap: { // (saturated or unsatured) application of closure; mostly handled by runtime
                object ** args = static_cast<object **>(LEAN_ALLOCA(expr_ap_args(e).size() * sizeof(object *))); // NOLINT
                for (size_t i = 0; i < expr_ap_args(e).size(); i++) {
                    args[i] = eval_arg(expr_ap_args(e)[i]).m_obj;
                }
                object * r = apply_n(var(expr_ap_fun(e)).m_obj, expr_ap_args(e).size(), args);
                return r;
            }
            case expr_kind::Box: // box unboxed value
                return box_t(var(expr_box_obj(e)), expr_box_type(e));
            case expr_kind::Unbox: // unbox boxed value
                return unbox_t(var(expr_unbox_obj(e)).m_obj, t);
            case expr_kind::Lit: // load numeric or string literal
                switch (lit_val_tag(expr_lit_val(e))) {
                    case lit_val_kind::Num: {
                        nat const & n = lit_val_num(expr_lit_val(e));
                        switch (t) {
                            case type::Float:
                                return value::from_float(lean_float_of_nat(n.raw()));
                            case type::Float32:
                                return value::from_float32(lean_float32_of_nat(n.raw()));
                            case type::UInt8:
                            case type::UInt16:
                            case type::UInt32:
                            case type::USize:
                                return lean_usize_of_nat(n.raw());
                            case type::UInt64:
                                return lean_uint64_of_nat(n.raw());
                            // `nat` literal
                            case type::Object:
                            case type::Tagged:
                            case type::TObject:
                                return n.to_obj_arg();
                            case type::Irrelevant:
                            case type::Void:
                                break;
                            case type::Union:
                            case type::Struct:
                                break;
                        }
                        throw exception("invalid instruction");
                    }
                    case lit_val_kind::Str:
                        return lit_val_str(expr_lit_val(e)).to_obj_arg();
                    case lit_val_kind::ByteArray:
                        return lit_val_byte_array(expr_lit_val(e)).to_obj_arg();
                    case lit_val_kind::Float:
                        return value::from_float(lean_float_of_bits(lit_val_float_bits(expr_lit_val(e))));
                    case lit_val_kind::Float32:
                        return value::from_float32(lean_float32_of_bits(lit_val_float32_bits(expr_lit_val(e))));
                }
                break;
            case expr_kind::IsShared:
                return !is_exclusive(var(expr_is_shared_obj(e)).m_obj);
            case expr_kind::IsTaggedPtr:
                return !is_scalar(var(expr_is_tagged_ptr_obj(e)).m_obj);
        }
        throw exception(sstream() << "unexpected instruction kind " << static_cast<unsigned>(expr_tag(e)));
    }

    unsigned m_check_tick = 0;
    /** \brief Same as `check_system`, but only every fourth time; compiled code can afford a coarser check. */
    inline void check_system_sampled() {
        if (LEAN_UNLIKELY((++m_check_tick & 3) == 0)) check_system();
    }

    void check_system() {
        try {
            lean::check_system("interpreter");
        } catch (stack_space_exception & ex) {
            sstream ss;
            ss << ex.what() << "\n";
            ss << "interpreter stacktrace:\n";
            for (unsigned i = 0; i < m_call_stack.size(); i++) {
                ss << "#" << (i + 1) << " " << m_call_stack[m_call_stack.size() - i - 1].m_fn << "\n";
            }
            throw throwable(ss);
        }
    }

    value eval_body(fn_body const & b0) {
        check_system();

        // make reference reassignable...
        std::reference_wrapper<fn_body const> b(b0);
        while (true) {
            DEBUG_CODE(lean_trace(*g_interpreter_step,
                                  tout() << std::string(m_call_stack.size(), ' ') << format_fn_body_head(b) << "\n";);)
            switch (fn_body_tag(b)) {
                case fn_body_kind::VDecl: { // variable declaration
                    expr const & e = fn_body_vdecl_expr(b);
                    fn_body const & cont = fn_body_vdecl_cont(b);
                    // tail recursion?
                    if (expr_tag(e) == expr_kind::FAp && fn_body_tag(cont) == fn_body_kind::Ret &&
                        !arg_is_irrelevant(fn_body_ret_arg(cont)) &&
                        arg_var_id(fn_body_ret_arg(cont)) == fn_body_vdecl_var(b) &&
                        expr_fap_fun(e) == get_frame().m_fn) {
                        // tail recursion! copy argument values to parameter slots and reset `b`
                        array_ref<arg> const & args = expr_fap_args(e);
                        // argument and parameter slots may overlap, so first copy arguments to end of stack
                        size_t old_size = m_arg_stack.size();
                        push_args(args);
                        // now copy to parameter slots
                        for (size_t i = 0; i < args.size(); i++) {
                            m_arg_stack[get_frame().m_arg_bp + i] = m_arg_stack[old_size + i];
                        }
                        m_arg_stack.shrink(old_size);
                        b = b0;
                        check_system();
                        break;
                    }
                    value v = eval_expr(fn_body_vdecl_expr(b), fn_body_vdecl_type(b));
                    // NOTE: `var` must be called *after* `eval_expr` because the stack may get resized and invalidate
                    // the pointer
                    var(fn_body_vdecl_var(b)) = v;
                    DEBUG_CODE(lean_trace(*g_interpreter_step,
                                          tout() << std::string(m_call_stack.size(), ' ') << "=> x_";
                                          tout() << fn_body_vdecl_var(b).get_small_value() << " = ";
                                          print_value(tout(), var(fn_body_vdecl_var(b)), fn_body_vdecl_type(b));
                                          tout() << "\n";);)
                    b = fn_body_vdecl_cont(b);
                    break;
                }
                case fn_body_kind::JDecl: { // join-point declaration; store in stack slot just like variables
                    get_jp(fn_body_jdecl_id(b)) = &b.get();
                    b = fn_body_jdecl_cont(b);
                    break;
                }
                case fn_body_kind::Set: { // set boxed field of unique reference
                    object * o = var(fn_body_set_var(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set(o, fn_body_set_idx(b).get_small_value(), eval_arg(fn_body_set_arg(b)).m_obj);
                    b = fn_body_set_cont(b);
                    break;
                }
                case fn_body_kind::SetTag: { // set constructor tag of unique reference
                    object * o = var(fn_body_set_tag_var(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set_tag(o, fn_body_set_tag_cidx(b).get_small_value());
                    b = fn_body_set_tag_cont(b);
                    break;
                }
                case fn_body_kind::USet: { // set USize field of unique reference
                    object * o = var(fn_body_uset_target(b)).m_obj;
                    lean_assert(is_exclusive(o));
                    cnstr_set_usize(o, fn_body_uset_idx(b).get_small_value(), var(fn_body_uset_source(b)).m_num);
                    b = fn_body_uset_cont(b);
                    break;
                }
                case fn_body_kind::SSet: { // set other unboxed field of unique reference
                    object * o = var(fn_body_sset_target(b)).m_obj;
                    size_t offset = fn_body_sset_idx(b).get_small_value() * sizeof(void *) +
                                    fn_body_sset_offset(b).get_small_value();
                    value v = var(fn_body_sset_source(b));
                    lean_assert(is_exclusive(o));
                    switch (fn_body_sset_type(b)) {
                        case type::Float: cnstr_set_float(o, offset, v.m_float); break;
                        case type::Float32: cnstr_set_float32(o, offset, v.m_float32); break;
                        case type::UInt8: cnstr_set_uint8(o, offset, v.m_num); break;
                        case type::UInt16: cnstr_set_uint16(o, offset, v.m_num); break;
                        case type::UInt32: cnstr_set_uint32(o, offset, v.m_num); break;
                        case type::UInt64: cnstr_set_uint64(o, offset, v.m_num); break;
                        case type::USize:
                        case type::Irrelevant:
                        case type::Void:
                        case type::Object:
                        case type::Tagged:
                        case type::TObject:
                        case type::Struct:
                        case type::Union:
                            throw exception(sstream() << "invalid instruction");
                    }
                    b = fn_body_sset_cont(b);
                    break;
                }
                case fn_body_kind::Inc: // increment reference counter
                    inc(var(fn_body_inc_var(b)).m_obj, fn_body_inc_val(b).get_small_value());
                    b = fn_body_inc_cont(b);
                    break;
                case fn_body_kind::Dec: { // decrement reference counter
                    size_t n = fn_body_dec_val(b).get_small_value();
                    for (size_t i = 0; i < n; i++) {
                        dec(var(fn_body_dec_var(b)).m_obj);
                    }
                    b = fn_body_dec_cont(b);
                    break;
                }
                case fn_body_kind::Del: // delete object of unique reference
                    lean_del_object(var(fn_body_del_var(b)).m_obj);
                    b = fn_body_del_cont(b);
                    break;
                case fn_body_kind::Case: { // branch according to constructor tag
                    array_ref<alt_core> const & alts = fn_body_case_alts(b);
                    unsigned tag;
                    value v = var(fn_body_case_var(b));
                    if (type_is_scalar(fn_body_case_var_type(b))) {
                        tag = v.m_num;
                    } else {
                        tag = lean_obj_tag(v.m_obj);
                    }
                    for (alt_core const & a : alts) {
                        switch (alt_core_tag(a)) {
                            case alt_core_kind::Ctor:
                                if (tag == ctor_info_tag(alt_core_ctor_info(a)).get_small_value()) {
                                    b = alt_core_ctor_cont(a);
                                    goto done;
                                }
                                break;
                            case alt_core_kind::Default:
                                b = alt_core_default_cont(a);
                                goto done;
                        }
                    }
                    throw exception("incomplete case");
                    done: break;
                }
                case fn_body_kind::Ret:
                    return eval_arg(fn_body_ret_arg(b));
                case fn_body_kind::Jmp: { // jump to join-point
                    fn_body const & jp = *get_jp(fn_body_jmp_jp(b));
                    lean_assert(fn_body_jdecl_params(jp).size() == fn_body_jmp_args(b).size());
                    for (size_t i = 0; i < fn_body_jdecl_params(jp).size(); i++) {
                        var(param_var(fn_body_jdecl_params(jp)[i])) = eval_arg(fn_body_jmp_args(b)[i]);
                    }
                    b = fn_body_jdecl_body(jp);
                    break;
                }
                case fn_body_kind::Unreachable:
                    throw exception("unreachable code");
            }
        }
    }

    /** \brief Call the body of `d`, assuming that its arguments have already been pushed */
    value eval_decl_body(decl const & d) {
        fn_body const & b = decl_fun_body(d);
        m_arg_stack.resize(get_frame().m_arg_bp + decl_max_var(d).get_small_value());
        m_jp_stack.resize(get_frame().m_jp_bp + decl_max_jp(d).get_small_value());
        return eval_body(b);
    }

    // specify argument base pointer explicitly because we've usually already pushed some function arguments
    void push_frame(decl const & d, size_t arg_bp) {
        DEBUG_CODE({
            lean_trace(*g_interpreter_call,
                       tout() << std::string(m_call_stack.size(), ' ')
                              << decl_fun_id(d);
                       for (size_t i = arg_bp; i < m_arg_stack.size(); i++) {
                           tout() << " "; print_value(tout(), m_arg_stack[i], param_type(decl_params(d)[i - arg_bp]));
                       }
                       tout() << "\n";);
        });
        m_call_stack.emplace_back(decl_fun_id(d), arg_bp, m_jp_stack.size());
    }

    void pop_frame(value DEBUG_CODE(r), type DEBUG_CODE(t)) {
        m_arg_stack.shrink(get_frame().m_arg_bp);
        m_jp_stack.shrink(get_frame().m_jp_bp);
        m_call_stack.pop_back();
        DEBUG_CODE({
            lean_trace(*g_interpreter_call,
                       tout() << std::string(m_call_stack.size(), ' ')
                              << "=> ";
                       print_value(tout(), r, t);
                       tout() << "\n";);
       });
    }

    void fill_entry_meta(symbol_cache_entry & e) {
        array_ref<param> const & ps = decl_params(e.m_decl);
        e.m_params.reserve(ps.size());
        for (param const & p : ps) {
            e.m_params.push_back({ param_type(p), param_borrow(p), type_is_scalar(param_type(p)) });
        }
        e.m_ret_type = decl_type(e.m_decl);
    }

    symbol_cache_entry & lookup_symbol_ref(name const & fn, b_obj_arg mod = box(0)) {
        object * k = fn.raw();
        if (!is_persistent_object(k) || (!is_scalar(mod) && !lean_is_persistent(mod)))
            return lookup_symbol_core(fn, mod);
        if (!m_symbol_ptr_cache)
            m_symbol_ptr_cache = std::make_unique<symbol_ptr_cache_entry[]>(symbol_ptr_cache_size);
        auto & c = m_symbol_ptr_cache[(reinterpret_cast<size_t>(k) >> 4) & (symbol_ptr_cache_size - 1)];
        if (c.m_key != k || c.m_module != mod) {
            c.m_val = &lookup_symbol_core(fn, mod);
            c.m_key = k;
            c.m_module = mod;
        }
        return *c.m_val;
    }

    symbol_cache_entry & lookup_symbol_core(name const & fn, b_obj_arg mod) {
        auto e = m_symbol_cache.find(fn);
        if (e != m_symbol_cache.end()) return e->second;
        // Task scheduling determines which worker first resolves a symbol.
        scope_restore_num_heartbeats restore;
        symbol_cache_entry e_new;
        std::tie(e_new.m_decl, e_new.m_mod) = get_decl(fn, mod);
        object * key = e_new.m_decl.raw();
        e_new.m_shareable = m_caches->m_imports && e_new.m_mod != 0 && is_persistent_object(key);
        if (e_new.m_shareable) {
            auto & syms = m_caches->m_imports->m_symbols;
            auto found = syms.find(key);
            if (found != syms.end()) return found->second;
        }
        fill_entry_meta(e_new);
        e_new.m_native = lookup_native(e_new);
        if (e_new.m_shareable)
            return m_caches->m_imports->m_symbols.emplace(key, std::move(e_new)).first->second;
        return m_symbol_cache.emplace(decl_fun_id(e_new.m_decl), std::move(e_new)).first->second;
    }

    native_symbol_cache_entry lookup_native(symbol_cache_entry const & e) {
        bool cacheable = e.m_shareable && m_prefer_native;
        std::shared_lock<std::shared_mutex> lock(*g_native_symbol_cache_mutex);
        if (cacheable) {
            auto ne = g_native_symbol_cache->find(e.m_decl.raw());
            if (ne != g_native_symbol_cache->end()) return ne->second;
        }
        bool is_extern = decl_tag(e.m_decl) == decl_kind::Extern;
        bool may_have_native = is_extern || !is_from_non_native_module(e.m_mod);
        lock.unlock();
        name const & fn = decl_fun_id(e.m_decl);
        native_symbol_cache_entry result{nullptr, false};
        if (is_extern) result.m_prim = find_prim(fn);
        if (may_have_native && (m_prefer_native || is_extern || has_init_attribute(m_env, e.m_mod, fn))) {
            string_ref mangled = get_symbol_stem(m_env, e.m_mod, fn);
            string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
            // check for boxed version first
            if (void *p_boxed = lookup_symbol_in_cur_exe(boxed_mangled.data())) {
                result.m_addr = p_boxed;
                result.m_boxed = true;
            } else {
                // `@[export]` affects only the unboxed symbol name
                if (optional<name> n = get_export_name_for(m_env, e.m_mod, fn)) {
                    mangled = n->get_string();
                }
                if (void *p = lookup_symbol_in_cur_exe(mangled.data())) {
                    // if there is no boxed version, there are no unboxed parameters, so use default version
                    result.m_addr = p;
                }
            }
        }
        if (cacheable) {
            std::unique_lock<std::shared_mutex> write_lock(*g_native_symbol_cache_mutex);
            g_native_symbol_cache->emplace(e.m_decl.raw(), result);
        }
        return result;
    }

    /** \brief Whether `mod` is an imported module without native code. Requires `g_native_symbol_cache_mutex`. */
    bool is_from_non_native_module(decl_mod mod) {
        if (mod == 0 || g_non_native_modules->empty())
            return false;
        name mod_name(lean_ir_get_module_name_at(m_env.raw(), box(mod)));
        return !mod_name.is_anonymous() && g_non_native_modules->find(mod_name) != g_non_native_modules->end();
    }

    /** \brief Retrieve Lean declaration and its module from elab_environment. */
    std::pair<decl, decl_mod> get_decl(name const & fn, b_obj_arg mod = box(0)) {
        option_ref<object_ref> r = find_ir_decl(m_env, mod, fn);
        if (!r) {
            if (lean_is_meta_restricted())
                throw exception(sstream() << "(interpreter) unknown declaration '" << fn << "'; note that code generation is disabled by `meta.restrict`");
            throw exception(sstream() << "(interpreter) unknown declaration '" << fn << "'");
        }
        object_ref p = r.get().value();
        return { cnstr_get_ref_t<decl>(p, 0), unbox(cnstr_get(p.raw(), 1)) };
    }

    /** \brief Evaluate nullary function ("constant"). */
    value load(name const & fn, b_obj_arg mod, type t) {
        auto cached_entry = m_constant_cache.find(fn);
        if (cached_entry != m_constant_cache.end()) {
            auto cached = cached_entry->second;
            return cached.m_val;
        }
        auto o_entry = g_init_globals->find(fn);
        if (o_entry != g_init_globals->end()) {
            // persistent, so no `inc` needed
            auto o = o_entry->second;
            return type_is_scalar(t) ? unbox_t(o, t) : o;
        }

        symbol_cache_entry & e = lookup_symbol_ref(fn, mod);
        if (e.m_native.m_addr) {
            // we can assume that all native code has been initialized (see e.g. `evalConst`)

            // constants do not have boxed wrappers, but we'll survive
            switch (t) {
                case type::Float: return value::from_float(*static_cast<double *>(e.m_native.m_addr));
                case type::Float32: return value::from_float32(*static_cast<float *>(e.m_native.m_addr));
                case type::UInt8: return *static_cast<uint8 *>(e.m_native.m_addr);
                case type::UInt16: return *static_cast<uint16 *>(e.m_native.m_addr);
                case type::UInt32: return *static_cast<uint32 *>(e.m_native.m_addr);
                case type::UInt64: return *static_cast<uint64 *>(e.m_native.m_addr);
                case type::USize: return *static_cast<size_t *>(e.m_native.m_addr);
                case type::Object:
                case type::Tagged:
                case type::TObject:
                case type::Irrelevant:
                case type::Void:
                    return *static_cast<object **>(e.m_native.m_addr);
                case type::Struct:
                case type::Union:
                    throw exception("not implemented yet");
            }
        }

        /*
        Suppose tasks A and B both read the interpreted constant `def xs := List.range 10000`.
        If A runs first on a worker with an empty cache, it allocates 10000 list cells. If B
        runs first on that worker and A reuses its cache, A allocates none. Charging A for
        building the list could make it exceed `maxHeartbeats` depending on task scheduling.

        Restore the caller's heartbeat count after we initialize and cache the constant.
        Allocations made by the caller, e.g. when mapping a function over `xs`, still count.
        */
        scope_restore_num_heartbeats restore;
        // no native code, so might be part of the current module
        if (get_regular_init_fn_name_for(m_env, e.m_mod, fn)) {
            // We don't know whether `[init]` decls can be re-executed, so let's not.
            throw exception(sstream() << "cannot evaluate `[init]` declaration '" << fn << "' in the same module");
        }
        // `Unreachable` can be from `mkDummyExternDecl`, which may mean that we failed to run the
        // initializer, suggesting some incorrect `meta` phase setup. Let's make sure we give a
        // better signal than a segfault in that case.
        if (fn_body_tag(decl_fun_body(e.m_decl)) == fn_body_kind::Unreachable)
            throw exception(sstream() << "interpreter: cannot evaluate '" << fn
                << "', its IR body is unreachable (likely a dummy extern from incorrect `meta` phase setup)");
        size_t old_size = m_arg_stack.size();
        value r;
        if (ccode * code = entry_code(e, true)) {
            r = run(code, old_size);
            m_arg_stack.shrink(old_size);
        } else {
            push_frame(e.m_decl, old_size);
            r = eval_decl_body(e.m_decl);
            pop_frame(r, t);
        }
        m_constant_cache.insert({ fn, constant_cache_entry { type_is_scalar(t), r } });
        return r;
    }

    /* Evaluates primitive `k` as its native implementation does, respecting the IR borrow flags of
       its parameters: see `Array.uget [◾, &obj, usize, ◾] tobj` etc. */
    template<typename ArgAt>
    value eval_prim(prim_kind k, ArgAt const & arg_at) {
        auto n = [&](size_t i) { return arg_at(i).m_num; };
        auto obj = [&](size_t i) { return arg_at(i).m_obj; };
        switch (k) {
        case prim_kind::usize_add: return lean_usize_add(n(0), n(1));
        case prim_kind::usize_sub: return lean_usize_sub(n(0), n(1));
        case prim_kind::usize_mul: return lean_usize_mul(n(0), n(1));
        case prim_kind::usize_div: return lean_usize_div(n(0), n(1));
        case prim_kind::usize_mod: return lean_usize_mod(n(0), n(1));
        case prim_kind::usize_land: return lean_usize_land(n(0), n(1));
        case prim_kind::usize_lor: return lean_usize_lor(n(0), n(1));
        case prim_kind::usize_xor: return lean_usize_xor(n(0), n(1));
        case prim_kind::usize_shift_left: return lean_usize_shift_left(n(0), n(1));
        case prim_kind::usize_shift_right: return lean_usize_shift_right(n(0), n(1));
        case prim_kind::usize_dec_eq: return lean_usize_dec_eq(n(0), n(1));
        case prim_kind::usize_dec_lt: return lean_usize_dec_lt(n(0), n(1));
        case prim_kind::usize_dec_le: return lean_usize_dec_le(n(0), n(1));
        case prim_kind::usize_of_nat: return lean_usize_of_nat(obj(0));
        case prim_kind::usize_to_nat: return lean_usize_to_nat(n(0));
        case prim_kind::usize_to_uint64: return lean_usize_to_uint64(n(0));
        case prim_kind::uint64_add: return lean_uint64_add(n(0), n(1));
        case prim_kind::uint64_sub: return lean_uint64_sub(n(0), n(1));
        case prim_kind::uint64_mul: return lean_uint64_mul(n(0), n(1));
        case prim_kind::uint64_div: return lean_uint64_div(n(0), n(1));
        case prim_kind::uint64_mod: return lean_uint64_mod(n(0), n(1));
        case prim_kind::uint64_land: return lean_uint64_land(n(0), n(1));
        case prim_kind::uint64_lor: return lean_uint64_lor(n(0), n(1));
        case prim_kind::uint64_xor: return lean_uint64_xor(n(0), n(1));
        case prim_kind::uint64_shift_left: return lean_uint64_shift_left(n(0), n(1));
        case prim_kind::uint64_shift_right: return lean_uint64_shift_right(n(0), n(1));
        case prim_kind::uint64_dec_eq: return lean_uint64_dec_eq(n(0), n(1));
        case prim_kind::uint64_dec_lt: return lean_uint64_dec_lt(n(0), n(1));
        case prim_kind::uint64_dec_le: return lean_uint64_dec_le(n(0), n(1));
        case prim_kind::uint64_to_usize: return lean_uint64_to_usize(n(0));
        case prim_kind::array_uget: return lean_array_uget(obj(1), n(2));
        case prim_kind::array_uget_borrowed:
            return const_cast<object *>(lean_array_uget_borrowed(obj(1), n(2)));
        case prim_kind::array_uset: return lean_array_uset(obj(1), n(2), obj(3));
        case prim_kind::array_usize: return lean_array_size(obj(1));
        case prim_kind::array_size: return lean_array_get_size(obj(1));
        case prim_kind::array_ensure_exclusive:
            return lean_ensure_exclusive_array(obj(1));
        case prim_kind::array_set_exclusive_no_dec:
            return lean_array_fset_exclusive_no_dec(obj(1), obj(2), obj(3));
        case prim_kind::array_uset_exclusive_no_dec:
            return lean_array_uset_exclusive_no_dec(obj(1), n(2), obj(3));
        case prim_kind::nat_add: return lean_nat_add(obj(0), obj(1));
        case prim_kind::nat_sub: return lean_nat_sub(obj(0), obj(1));
        case prim_kind::nat_mul: return lean_nat_mul(obj(0), obj(1));
        case prim_kind::nat_dec_lt: return lean_nat_dec_lt(obj(0), obj(1));
        case prim_kind::nat_dec_le: return lean_nat_dec_le(obj(0), obj(1));
        case prim_kind::nat_dec_eq: return lean_nat_dec_eq(obj(0), obj(1));
        case prim_kind::nat_div: return lean_nat_div(obj(0), obj(1));
        case prim_kind::nat_mod: return lean_nat_mod(obj(0), obj(1));
        case prim_kind::string_dec_eq: return lean_string_dec_eq(obj(0), obj(1));
        case prim_kind::string_utf8_byte_size: return lean_string_utf8_byte_size(obj(0));
        case prim_kind::uint32_dec_eq: return lean_uint32_dec_eq(n(0), n(1));
        case prim_kind::none: break;
        }
        lean_unreachable();
    }

    value call(name const & fn, b_obj_arg mod, array_ref<arg> const & args) {
        size_t old_size = m_arg_stack.size();
        value r;
        symbol_cache_entry & e = lookup_symbol_ref(fn, mod);
        if (e.m_native.m_prim != prim_kind::none)
            return eval_prim(e.m_native.m_prim, [&](size_t i) { return eval_arg(args[i]); });
        type t = e.m_ret_type;
        if (e.m_native.m_addr) {
            object ** args2 = static_cast<object **>(LEAN_ALLOCA(args.size() * sizeof(object *))); // NOLINT
            for (size_t i = 0; i < args.size(); i++) {
                type t = e.m_params[i].m_type;
                args2[i] = box_t(eval_arg(args[i]), t);
                if (e.m_native.m_boxed && e.m_params[i].m_borrow) {
                    // NOTE: If we chose the boxed version where the IR chose the unboxed one, we need to manually increment
                    // originally borrowed parameters because the wrapper will decrement these after the call.
                    // Basically the wrapper is more homogeneous (removing both unboxed and borrowed parameters) than we
                    // would need in this instance.
                    // A scalar parameter would break this: `box_t` allocates a box that this call alone owns and the
                    // wrapper's decrement frees. `Lean.IR.ToIR.lowerParam` establishes that such a parameter is owned.
                    lean_assert(!type_is_scalar(t));
                    inc(args2[i]);
                }
            }
            push_frame(e.m_decl, old_size);
            lean_assert(!type_is_scalar(t) || e.m_native.m_boxed);
            object * o = curry(e.m_native.m_addr, args.size(), args2);
            if (type_is_scalar(t)) {
                // NOTE: this unboxing does not exist in the IR, so we should manually consume `o`
                r = unbox_t(o, t);
                lean_dec(o);
            } else {
                r = o;
            }
        } else {
            throw_if_extern(e, fn);
            // evaluate args in old stack frame
            push_args(args);
            if (ccode * code = entry_code(e)) {
                r = run(code, old_size);
                m_arg_stack.shrink(old_size);
                return r;
            }
            push_frame(e.m_decl, old_size);
            r = eval_decl_body(e.m_decl);
        }
        pop_frame(r, t);
        return r;
    }

    void throw_if_extern(symbol_cache_entry const & e, name const & fn) {
        if (decl_tag(e.m_decl) == decl_kind::Extern) {
            string_ref mangled = get_symbol_stem(m_env, e.m_mod, fn);
            string_ref boxed_mangled = mk_mangled_boxed_name(mangled);
            throw exception(sstream() << "Could not find native implementation of external declaration '" << fn
                                      << "' (symbols '" << boxed_mangled.data() << "' or '" << mangled.data() << "').\n"
                                      << "For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` "
                                      << "in the relevant `lean_exe` statement in your `lakefile.lean`.");
        }
    }

    ccode * get_code(decl const & d, code_entry & entry, bool force = false) {
        if (entry.m_tried) return entry.m_code.get();
        if (!force && ++entry.m_calls < g_ir_compile_threshold) return nullptr;
        entry.m_tried = true;
        try {
            auto c = std::make_unique<ccode>();
            c->m_fn = decl_fun_id(d);
            ir_compiler(*c).compile(d);
            entry.m_code = std::move(c);
        } catch (exception &) {
            // fall back to the generic interpreter, which reports problems when (and if) they are executed
            return nullptr;
        }
        return entry.m_code.get();
    }

    static bool can_compile(decl const & d) {
        return g_ir_compile_enabled && is_persistent_object(d.raw()) && decl_tag(d) == decl_kind::Fun;
    }

    ccode * entry_code(symbol_cache_entry & s, bool force = false) {
        if (s.m_compiled.m_tried) return s.m_compiled.m_code.get();
        return can_compile(s.m_decl) ? get_code(s.m_decl, s.m_compiled, force) : nullptr;
    }

    static value compiled_arg(cnode const * n, value const * fp, size_t i) {
        uint32_t idx = n->m_args[i];
        return idx == IRRELEVANT_ARG ? value(box(0)) : fp[idx];
    }

    /** \brief Call `s` with the arguments `n->m_args` read from the compiled frame at `bp`. */
    value call_node(symbol_cache_entry & s, cnode const * n, size_t bp) {
        value * fp = m_arg_stack.data() + bp;
        if (s.m_native.m_prim != prim_kind::none)
            return eval_prim(s.m_native.m_prim, [&](size_t i) { return compiled_arg(n, fp, i); });
        if (s.m_native.m_addr) {
            return call_native_node(s, n, fp);
        }
        throw_if_extern(s, n->m_fn);
        ccode * code = entry_code(s);
        size_t nb = m_arg_stack.size();
        m_arg_stack.resize(nb + (code ? code->m_frame_size : n->m_nargs));
        fp = m_arg_stack.data() + bp;
        for (uint32_t i = 0; i < n->m_nargs; i++)
            m_arg_stack[nb + i] = compiled_arg(n, fp, i);
        if (code) {
            value r = run(code, nb);
            m_arg_stack.shrink(nb);
            return r;
        }
        push_frame(s.m_decl, nb);
        type t = s.m_ret_type;
        value r = eval_decl_body(s.m_decl);
        pop_frame(r, t);
        return r;
    }

    __attribute__((noinline)) value call_native_node(symbol_cache_entry & s, cnode const * n, value * fp) {
        object ** args2 = static_cast<object **>(LEAN_ALLOCA(n->m_nargs * sizeof(object *))); // NOLINT
        for (uint32_t i = 0; i < n->m_nargs; i++) {
            type t = s.m_params[i].m_type;
            value v = compiled_arg(n, fp, i);
            args2[i] = LEAN_LIKELY(!s.m_params[i].m_scalar) ? v.m_obj : box_t(v, t);
            if (s.m_native.m_boxed && s.m_params[i].m_borrow) {
                // see `call`
                lean_assert(!type_is_scalar(t));
                inc(args2[i]);
            }
        }
        object * o = curry(s.m_native.m_addr, n->m_nargs, args2);
        type t = s.m_ret_type;
        if (type_is_scalar(t)) {
            lean_assert(s.m_native.m_boxed);
            value r = unbox_t(o, t);
            lean_dec(o);
            return r;
        }
        return o;
    }

    symbol_cache_entry & callee(cnode const * n) {
        if (LEAN_LIKELY(n->m_sym != nullptr)) return *n->m_sym;
        auto & sym = lookup_symbol_ref(n->m_fn, n->m_mod.raw());
        if (sym.m_shareable) n->m_sym = &sym;
        return sym;
    }

    __attribute__((noinline)) value pap_node(cnode const * n, value * fp) {
        symbol_cache_entry & sym = callee(n);
        if (sym.m_native.m_addr) {
            // point closure directly at native symbol
            object * cls = alloc_closure(sym.m_native.m_addr, sym.m_params.size(), n->m_nargs);
            for (unsigned i = 0; i < n->m_nargs; i++) {
                closure_set(cls, i, compiled_arg(n, fp, i).m_obj);
            }
            return cls;
        } else {
            // point closure at interpreter stub
            object ** args = static_cast<object **>(LEAN_ALLOCA(n->m_nargs * sizeof(object *))); // NOLINT
            for (unsigned i = 0; i < n->m_nargs; i++) {
                args[i] = compiled_arg(n, fp, i).m_obj;
            }
            return mk_stub_closure(sym.m_decl, n->m_nargs, args);
        }
    }

    __attribute__((noinline)) value ap_node(cnode const * n, value * fp) {
        object ** args = static_cast<object **>(LEAN_ALLOCA(n->m_nargs * sizeof(object *))); // NOLINT
        for (uint32_t i = 0; i < n->m_nargs; i++) {
            args[i] = compiled_arg(n, fp, i).m_obj;
        }
        return apply_n(fp[n->m_a].m_obj, n->m_nargs, args);
    }

    /** \brief Execute compiled code in the frame starting at `bp`; the arguments are already stored there. */
    value run(ccode const * c, size_t bp) {
        check_system_sampled();
        m_arg_stack.resize(bp + c->m_frame_size);
        value * fp = m_arg_stack.data() + bp;
#define LEAN_IR_ARG(i) ((i) == IRRELEVANT_ARG ? value(box(0)) : fp[(i)])
#define LEAN_IR_REFRESH() (fp = m_arg_stack.data() + bp)
        cnode const * n = c->m_entry;
        while (true) {
            switch (n->m_kind) {
            case ck::Ctor: {
                object * o = alloc_cnstr(n->m_a, n->m_b, n->m_c);
                for (uint32_t i = 0; i < n->m_nargs; i++) {
                    cnstr_set(o, i, LEAN_IR_ARG(n->m_args[i]).m_obj);
                }
                fp[n->m_dst] = o;
                n = n->m_next;
                break;
            }
            case ck::ConstBox:
                fp[n->m_dst] = n->m_lit;
                n = n->m_next;
                break;
            case ck::Reset: {
                object * o = fp[n->m_a].m_obj;
                if (is_exclusive(o)) {
                    for (uint32_t i = 0; i < n->m_b; i++) {
                        cnstr_release(o, i);
                    }
                    fp[n->m_dst] = o;
                } else {
                    dec_ref(o);
                    fp[n->m_dst] = box(0);
                }
                n = n->m_next;
                break;
            }
            case ck::Reuse: {
                object * o = fp[static_cast<uint32_t>(n->m_lit.m_num)].m_obj;
                if (is_scalar(o)) {
                    // fall back to regular allocation
                    if (n->m_flag) {
                        fp[n->m_dst] = box(n->m_a);
                    } else {
                        object * r = alloc_cnstr(n->m_a, n->m_b, n->m_c);
                        for (uint32_t i = 0; i < n->m_nargs; i++) {
                            cnstr_set(r, i, LEAN_IR_ARG(n->m_args[i]).m_obj);
                        }
                        fp[n->m_dst] = r;
                    }
                } else {
                    // create new constructor object in-place
                    if (reinterpret_cast<uintptr_t>(n->m_obj)) {
                        cnstr_set_tag(o, n->m_a);
                    }
                    for (uint32_t i = 0; i < n->m_nargs; i++) {
                        cnstr_set(o, i, LEAN_IR_ARG(n->m_args[i]).m_obj);
                    }
                    fp[n->m_dst] = o;
                }
                n = n->m_next;
                break;
            }
            case ck::Proj:
                fp[n->m_dst] = cnstr_get(fp[n->m_a].m_obj, n->m_b);
                n = n->m_next;
                break;
            case ck::UProj:
                fp[n->m_dst] = cnstr_get_usize(fp[n->m_a].m_obj, n->m_b);
                n = n->m_next;
                break;
            case ck::SProj: {
                object * o = fp[n->m_a].m_obj;
                value v;
                switch (n->m_ty) {
                    case type::Float: v = value::from_float(cnstr_get_float(o, n->m_b)); break;
                    case type::Float32: v = value::from_float32(cnstr_get_float32(o, n->m_b)); break;
                    case type::UInt8: v = cnstr_get_uint8(o, n->m_b); break;
                    case type::UInt16: v = cnstr_get_uint16(o, n->m_b); break;
                    case type::UInt32: v = cnstr_get_uint32(o, n->m_b); break;
                    case type::UInt64: v = cnstr_get_uint64(o, n->m_b); break;
                    default: lean_unreachable();
                }
                fp[n->m_dst] = v;
                n = n->m_next;
                break;
            }
            case ck::Fap: {
                value r = call_node(callee(n), n, bp);
                LEAN_IR_REFRESH();
                fp[n->m_dst] = r;
                n = n->m_next;
                break;
            }
            case ck::FapSelfTail: {
                // tail recursion! copy argument values to parameter slots and restart
                // argument and parameter locations may overlap, so first copy arguments to the end of the stack
                size_t old_size = m_arg_stack.size();
                m_arg_stack.resize(old_size + n->m_nargs);
                LEAN_IR_REFRESH();
                value * tmp = m_arg_stack.data() + old_size;
                for (uint32_t i = 0; i < n->m_nargs; i++) {
                    tmp[i] = LEAN_IR_ARG(n->m_args[i]);
                }
                for (uint32_t i = 0; i < n->m_nargs; i++) {
                    fp[i] = tmp[i];
                }
                m_arg_stack.shrink(old_size);
                check_system_sampled();
                n = c->m_entry;
                break;
            }
            case ck::Const: {
                value r = load(n->m_fn, n->m_mod.raw(), n->m_ty);
                LEAN_IR_REFRESH();
                fp[n->m_dst] = r;
                n = n->m_next;
                break;
            }
            case ck::Pap:
                fp[n->m_dst] = pap_node(n, fp);
                n = n->m_next;
                break;
            case ck::Ap: {
                value r = ap_node(n, fp);
                LEAN_IR_REFRESH();
                fp[n->m_dst] = r;
                n = n->m_next;
                break;
            }
            case ck::Box:
                fp[n->m_dst] = box_t(fp[n->m_a], n->m_ty);
                n = n->m_next;
                break;
            case ck::Unbox:
                fp[n->m_dst] = unbox_t(fp[n->m_a].m_obj, n->m_ty);
                n = n->m_next;
                break;
            case ck::LitObj:
                inc(n->m_obj);
                fp[n->m_dst] = n->m_obj;
                n = n->m_next;
                break;
            case ck::LitNum:
                fp[n->m_dst] = n->m_lit;
                n = n->m_next;
                break;
            case ck::IsShared:
                fp[n->m_dst] = !is_exclusive(fp[n->m_a].m_obj);
                n = n->m_next;
                break;
            case ck::IsTagged:
                fp[n->m_dst] = !is_scalar(fp[n->m_a].m_obj);
                n = n->m_next;
                break;
            case ck::Set: {
                object * o = fp[n->m_a].m_obj;
                lean_assert(is_exclusive(o));
                cnstr_set(o, n->m_b, LEAN_IR_ARG(n->m_c).m_obj);
                n = n->m_next;
                break;
            }
            case ck::SetTag: {
                object * o = fp[n->m_a].m_obj;
                lean_assert(is_exclusive(o));
                cnstr_set_tag(o, n->m_b);
                n = n->m_next;
                break;
            }
            case ck::USet: {
                object * o = fp[n->m_a].m_obj;
                lean_assert(is_exclusive(o));
                cnstr_set_usize(o, n->m_b, fp[n->m_c].m_num);
                n = n->m_next;
                break;
            }
            case ck::SSet: {
                object * o = fp[n->m_a].m_obj;
                value v = fp[n->m_c];
                lean_assert(is_exclusive(o));
                switch (n->m_ty) {
                    case type::Float: cnstr_set_float(o, n->m_b, v.m_float); break;
                    case type::Float32: cnstr_set_float32(o, n->m_b, v.m_float32); break;
                    case type::UInt8: cnstr_set_uint8(o, n->m_b, v.m_num); break;
                    case type::UInt16: cnstr_set_uint16(o, n->m_b, v.m_num); break;
                    case type::UInt32: cnstr_set_uint32(o, n->m_b, v.m_num); break;
                    case type::UInt64: cnstr_set_uint64(o, n->m_b, v.m_num); break;
                    default: lean_unreachable();
                }
                n = n->m_next;
                break;
            }
            case ck::Inc:
                inc(fp[n->m_a].m_obj, n->m_b);
                n = n->m_next;
                break;
            case ck::Dec:
                for (uint32_t i = 0; i < n->m_b; i++) {
                    dec(fp[n->m_a].m_obj);
                }
                n = n->m_next;
                break;
            case ck::Del:
                lean_del_object(fp[n->m_a].m_obj);
                n = n->m_next;
                break;
            case ck::Case: {
                value v = fp[n->m_a];
                unsigned tag = n->m_flag ? static_cast<unsigned>(v.m_num) : lean_obj_tag(v.m_obj);
                cnode const * next = nullptr;
                for (uint32_t i = 0; i < n->m_nalts; i++) {
                    ccase_alt const & a = n->m_alts[i];
                    if (a.m_default || a.m_tag == tag) {
                        next = a.m_body;
                        break;
                    }
                }
                if (!next) throw exception("incomplete case");
                n = next;
                break;
            }
            case ck::Ret:
                return LEAN_IR_ARG(n->m_a);
            case ck::Jmp: {
                cjp const * jp = n->m_jp;
                for (uint32_t i = 0; i < n->m_nargs; i++) {
                    fp[jp->m_params[i]] = LEAN_IR_ARG(n->m_args[i]);
                }
                n = jp->m_body;
                break;
            }
            case ck::JDecl:
                n = n->m_next;
                break;
            case ck::Unreachable:
                throw exception("unreachable code");
            }
        }
#undef LEAN_IR_ARG
#undef LEAN_IR_REFRESH
    }

    // closure stub
    object * stub_m(object ** args) {
        decl d(args[2]);
        size_t old_size = m_arg_stack.size();
        m_arg_stack.resize(old_size + decl_params(d).size());
        for (size_t i = 0; i < decl_params(d).size(); i++)
            m_arg_stack[old_size + i] = args[3 + i];
        if (can_compile(d)) {
            if (ccode * code = get_code(d, m_caches->m_stub_code[d.raw()])) {
                object * r = run(code, old_size).m_obj;
                m_arg_stack.shrink(old_size);
                return r;
            }
        }
        push_frame(d, old_size);
        object * r = eval_decl_body(d).m_obj;
        pop_frame(r, type::TObject);
        return r;
    }

    // static closure stub
    static object * stub_m_aux(object ** args) {
        elab_environment env(args[0]);
        options opts(args[1]);
        return with_interpreter<object *>(env, opts, decl_fun_id(TO_REF(decl, args[2])), [&](interpreter & interp) {
            return interp.stub_m(args);
        });
    }

    // python3 -c 'for i in range(1,17): print(f"    static object * stub_{i}_aux(" + ", ".join([f"object * x_{j}" for j in range(1,i+1)]) + ") { object * args[] = { " + ", ".join([f"x_{j}" for j in range(1,i+1)]) + " }; return interpreter::stub_m_aux(args); }")'
    static object * stub_1_aux(object * x_1) { object * args[] = { x_1 }; return interpreter::stub_m_aux(args); }
    static object * stub_2_aux(object * x_1, object * x_2) { object * args[] = { x_1, x_2 }; return interpreter::stub_m_aux(args); }
    static object * stub_3_aux(object * x_1, object * x_2, object * x_3) { object * args[] = { x_1, x_2, x_3 }; return interpreter::stub_m_aux(args); }
    static object * stub_4_aux(object * x_1, object * x_2, object * x_3, object * x_4) { object * args[] = { x_1, x_2, x_3, x_4 }; return interpreter::stub_m_aux(args); }
    static object * stub_5_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5) { object * args[] = { x_1, x_2, x_3, x_4, x_5 }; return interpreter::stub_m_aux(args); }
    static object * stub_6_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6 }; return interpreter::stub_m_aux(args); }
    static object * stub_7_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7 }; return interpreter::stub_m_aux(args); }
    static object * stub_8_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8 }; return interpreter::stub_m_aux(args); }
    static object * stub_9_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9 }; return interpreter::stub_m_aux(args); }
    static object * stub_10_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10 }; return interpreter::stub_m_aux(args); }
    static object * stub_11_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11 }; return interpreter::stub_m_aux(args); }
    static object * stub_12_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12 }; return interpreter::stub_m_aux(args); }
    static object * stub_13_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13 }; return interpreter::stub_m_aux(args); }
    static object * stub_14_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14 }; return interpreter::stub_m_aux(args); }
    static object * stub_15_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14, object * x_15) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14, x_15 }; return interpreter::stub_m_aux(args); }
    static object * stub_16_aux(object * x_1, object * x_2, object * x_3, object * x_4, object * x_5, object * x_6, object * x_7, object * x_8, object * x_9, object * x_10, object * x_11, object * x_12, object * x_13, object * x_14, object * x_15, object * x_16) { object * args[] = { x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11, x_12, x_13, x_14, x_15, x_16 }; return interpreter::stub_m_aux(args); }

    void * get_stub(unsigned params) {
        switch (params) {
            case 0: lean_unreachable();
            case 1: return reinterpret_cast<void *>(stub_1_aux);
            case 2: return reinterpret_cast<void *>(stub_2_aux);
            case 3: return reinterpret_cast<void *>(stub_3_aux);
            case 4: return reinterpret_cast<void *>(stub_4_aux);
            case 5: return reinterpret_cast<void *>(stub_5_aux);
            case 6: return reinterpret_cast<void *>(stub_6_aux);
            case 7: return reinterpret_cast<void *>(stub_7_aux);
            case 8: return reinterpret_cast<void *>(stub_8_aux);
            case 9: return reinterpret_cast<void *>(stub_9_aux);
            case 10: return reinterpret_cast<void *>(stub_10_aux);
            case 11: return reinterpret_cast<void *>(stub_11_aux);
            case 12: return reinterpret_cast<void *>(stub_12_aux);
            case 13: return reinterpret_cast<void *>(stub_13_aux);
            case 14: return reinterpret_cast<void *>(stub_14_aux);
            case 15: return reinterpret_cast<void *>(stub_15_aux);
            case 16: return reinterpret_cast<void *>(stub_16_aux);
            default: return reinterpret_cast<void *>(stub_m_aux);
        }
    }
public:
    explicit interpreter(elab_environment const & env, options const & opts) : m_env(env), m_opts(opts),
        m_prefer_native(opts.get_bool(*g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE)),
        m_caches(take_caches(env.raw(), m_prefer_native)), m_constant_cache(m_caches->m_constant_cache),
        m_symbol_cache(m_caches->m_symbol_cache), m_symbol_ptr_cache(m_caches->m_symbol_ptr_cache) {}

    interpreter(interpreter const &) = delete;

    ~interpreter() {
        if (m_caches->m_can_retain) leave_caches(m_caches.release());
    }

    /** A variant of `call` designed for external uses.
     *  * takes (owned) `object *`s instead of `arg`s.
     *  * supports under- and over-application.
     *  * supports "calling" (evaluating) nullary constants. */
    object * call_boxed(name const & fn, unsigned n, object ** args, b_obj_arg mod = box(0)) {
        const auto & e = lookup_symbol_ref(fn, mod);
        unsigned arity = decl_params(e.m_decl).size();
        object * r;
        if (arity == 0) {
            type t = decl_type(e.m_decl);
            r = box_t(load(fn, mod, t), t);
            if (!type_is_scalar(t)) {
                inc(r);
            }
        } else {
            // First allocate a closure with zero fixed parameters. This is slightly wasteful in the under-application
            // case, but simpler to handle.
            if (e.m_native.m_addr) {
                // `lookup_symbol` always prefers the boxed version for compiled functions, so nothing to do here
                r = alloc_closure(e.m_native.m_addr, arity, 0);
            } else {
                // `lookup_symbol` does not prefer the boxed version for interpreted functions, so check manually.
                decl d = e.m_decl;
                if (option_ref<decl> d_boxed = find_ir_decl_boxed(m_env, e.m_mod, fn)) {
                    d = *d_boxed.get();
                }
                r = mk_stub_closure(d, 0, nullptr);
            }
        }
        if (n > 0) {
            r = apply_n(r, n, args);
        }
        return r;
    }

    uint32 run_main(list_ref<string_ref> const & args) {
        decl d = get_decl("main").first;
        array_ref<param> const & params = decl_params(d);
        buffer<object *> call_args;
        if (params.size() == 2) { // List String -> IO _
            call_args.push_back(args.to_obj_arg());
        } else { // IO _
            lean_assert(params.size() == 1);
        }
        object * w = io_mk_world();
        call_args.push_back(w);
        w = call_boxed("main", call_args.size(), &call_args[0]);
        if (io_result_is_ok(w)) {
            int ret = 0;
            lean::expr ret_ty = m_env.get("main").get_type();
            if (is_arrow(ret_ty)) {
                ret_ty = binding_body(ret_ty);
            }
            // `IO UInt32` or `IO (P)Unit`
            if (is_const(app_arg(ret_ty), get_uint32_name())) {
                ret = unbox_uint32(io_result_get_value(w));
            }
            dec_ref(w);
            return ret;
        } else {
            io_result_show_error(w);
            dec_ref(w);
            return 1;
        }
    }

    /* Evaluates the nullary initializer `fn` declared in the module named `mod`. */
    object * eval_init(name const & fn, b_obj_arg mod) {
        const auto & e = lookup_symbol_ref(fn, mod);
        if (optional<name> decl_with_sorry = get_sorry_dep_at(m_env, e.m_mod, fn)) {
            throw exception(sstream() << "cannot evaluate code because '" << *decl_with_sorry
                << "' uses 'sorry' and/or contains errors");
        }
        return call_boxed(fn, 0, nullptr, mod);
    }

    /* `mod` is the name of the module declaring `decl` and `init_decl`. */
    object * run_init(name const & decl, name const & init_decl, b_obj_arg mod) {
        try {
            object * args[] = { io_mk_world() };
            object * r = call_boxed(init_decl, 1, args, mod);
            if (io_result_is_ok(r)) {
                object * o = io_result_get_value(r);
                mark_persistent(o);
                dec_ref(r);
                const auto & e = lookup_symbol_ref(decl, mod);
                if (e.m_native.m_addr) {
                    *((object **)e.m_native.m_addr) = o;
                } else {
                    g_init_globals->insert({ decl, o });
                }
                return lean_io_result_mk_ok(box(0));
            } else {
                return r;
            }
        } catch (exception & ex) {
            return io_result_mk_error(ex.what());
        }
    }
};

interpreter::caches * interpreter::g_all_caches = nullptr;
LEAN_THREAD_VALUE(bool, g_finalizing_caches, false);

std::mutex & interpreter::all_caches_mutex() {
    static std::mutex * m = new std::mutex(); // never destroyed: threads can exit after static destructors
    return *m;
}

interpreter::caches::caches(object * env, bool prefer_native) :
    m_env(env), m_prefer_native(prefer_native),
    m_can_retain(!g_finalizing_caches && lean_environment_imports_permanent(env)) {
    inc(env);
    if (!m_can_retain) return;
    object_ref modules(lean_environment_imported_modules(env));
    caches * previous = g_interpreter ? g_interpreter->m_caches.get() : left_caches();
    if (previous && previous->m_imports && previous->m_prefer_native == prefer_native &&
        previous->m_imports->m_modules.raw() == modules.raw()) {
        m_imports = previous->m_imports;
    } else {
        m_imports = std::make_shared<import_cache>(std::move(modules));
    }
    std::lock_guard<std::mutex> lock(all_caches_mutex());
    m_next = g_all_caches;
    if (m_next) m_next->m_prev = this;
    g_all_caches = this;
}

void interpreter::caches::unlink() {
    std::lock_guard<std::mutex> lock(all_caches_mutex());
    if (m_prev) m_prev->m_next = m_next; else g_all_caches = m_next;
    if (m_next) m_next->m_prev = m_prev;
}

interpreter::caches *& interpreter::left_caches() {
    LEAN_THREAD_PTR(caches, g_left_caches);
    return g_left_caches;
}

interpreter::caches * interpreter::take_caches(object * env, bool prefer_native) {
    caches *& left = left_caches();
    caches * c = left;
    if (c && c->m_env == env && c->m_prefer_native == prefer_native) {
        left = nullptr;
        return c;
    }
    return new caches(env, prefer_native);
}

void interpreter::leave_caches(caches * c) {
    caches *& left = left_caches();
    LEAN_THREAD_VALUE(bool, g_finalizer_registered, false);
    if (!g_finalizer_registered) {
        g_finalizer_registered = true;
        register_thread_finalizer([](void *) {
            // A reentrant interpreter must not leave another cache after this finalizer runs.
            g_finalizing_caches = true;
            delete std::exchange(left_caches(), nullptr);
        }, nullptr);
    }
    // Dropping a cached value can synchronously reenter the interpreter.
    delete std::exchange(left, c);
}

extern "C" object * lean_decl_get_sorry_dep(b_obj_arg env, b_obj_arg n);

optional<name> get_sorry_dep(elab_environment const & env, name const & n) {
    return option_ref<name>(lean_decl_get_sorry_dep(env.raw(), n.raw())).get();
}

object * run_boxed(elab_environment const & env, options const & opts, name const & fn, unsigned n, object **args) {
    if (optional<name> decl_with_sorry = get_sorry_dep(env, fn)) {
        throw exception(sstream() << "cannot evaluate code because '" << *decl_with_sorry
            << "' uses 'sorry' and/or contains errors");
    }
    return interpreter::with_interpreter<object *>(env, opts, fn, [&](interpreter & interp) { return interp.call_boxed(fn, n, args); });
}

uint32 run_main(elab_environment const & env, options const & opts, list_ref<string_ref> const & args) {
    return interpreter::with_interpreter<uint32>(env, opts, "main", [&](interpreter & interp) { return interp.run_main(args); });
}

/* runMain (env : Environment) (opts : Options) (args : List String) : BaseIO UInt32 */
extern "C" LEAN_EXPORT uint32_t lean_eval_main(b_obj_arg env, b_obj_arg opts, b_obj_arg args) {
    uint32 ret = run_main(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(list_ref<string_ref>, args));
    return ret;
}

extern "C" LEAN_EXPORT object * lean_eval_const(object * env, object * opts, object * c) {
    try {
        return mk_cnstr(1, run_boxed(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, c), 0, 0)).steal();
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}

/* runModInitCore (sym : @& String) : IO Bool */
extern "C" LEAN_EXPORT obj_res lean_run_mod_init_core(b_obj_arg  sym) {
    if (void * init = lookup_symbol_in_cur_exe(string_cstr(sym))) {
        auto init_fn = reinterpret_cast<object *(*)(uint8_t)>(init);
        uint8_t builtin = 0;
        object * r = init_fn(builtin);
        if (io_result_is_ok(r)) {
            dec_ref(r);
            return lean_io_result_mk_ok(box(true));
        } else {
            return r;
        }
    } else {
        return lean_io_result_mk_ok(box(false));
    }
}

extern "C" LEAN_EXPORT object * lean_run_init(object * env, object * opts, object * mod, object * decl, object * init_decl) {
    return interpreter::with_interpreter<object *>(TO_REF(elab_environment, env), TO_REF(options, opts), TO_REF(name, decl), [&](interpreter & interp) {
        return interp.run_init(TO_REF(name, decl), TO_REF(name, init_decl), mod);
    });
}

/* evalInitIn (env : @& Environment) (opts : @& Options) (mod constName : @& Name) : Except String α */
extern "C" LEAN_EXPORT object * lean_eval_init_in(object * env, object * opts, object * mod, object * c) {
    try {
        elab_environment const & e = TO_REF(elab_environment, env);
        name const & fn = TO_REF(name, c);
        object * r = interpreter::with_interpreter<object *>(e, TO_REF(options, opts), fn, [&](interpreter & interp) {
            return interp.eval_init(fn, mod);
        });
        return mk_cnstr(1, r).steal();
    } catch (exception & ex) {
        return mk_cnstr(0, string_ref(ex.what())).steal();
    }
}
}

void initialize_ir_interpreter() {
    if (getenv("LEAN_IR_NO_COMPILE")) ir::g_ir_compile_enabled = false;
    if (char const * t = getenv("LEAN_IR_COMPILE_THRESHOLD")) ir::g_ir_compile_threshold = atoi(t);
    ir::g_interpreter_prefer_native = new name({"interpreter", "prefer_native"});
    mark_persistent(ir::g_interpreter_prefer_native->raw());
    ir::g_init_globals = new name_hash_map<object *>();
    register_bool_option(*ir::g_interpreter_prefer_native, LEAN_DEFAULT_INTERPRETER_PREFER_NATIVE, "(interpreter) whether to use precompiled code where available");
    DEBUG_CODE({
        ir::g_interpreter_call = new name({"interpreter", "call"});
        mark_persistent(ir::g_interpreter_call->raw());
        register_trace_class(*ir::g_interpreter_call);
        ir::g_interpreter_step = new name({"interpreter", "step"});
        mark_persistent(ir::g_interpreter_step->raw());
        register_trace_class(*ir::g_interpreter_step);
    });
    ir::g_native_symbol_cache = new lean::unordered_map<object *, ir::native_symbol_cache_entry>();
    ir::g_non_native_modules = new name_hash_map<bool>();
    ir::g_native_symbol_cache_mutex = new std::shared_mutex();
}

void finalize_ir_interpreter() {
    delete ir::g_native_symbol_cache_mutex;
    delete ir::g_native_symbol_cache;
    delete ir::g_non_native_modules;
    DEBUG_CODE({
        delete ir::g_interpreter_call;
        delete ir::g_interpreter_step;
    });
    delete ir::g_init_globals;
    delete ir::g_interpreter_prefer_native;
}
}
