/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <limits>
#include <type_traits>
#include "kernel/replace_fn.h"
#include "kernel/declaration.h"
#include "kernel/kernel_exception.h"
#include "kernel/instantiate.h"

namespace lean {
/** \brief Instantiate `n` loose bound variables starting at index `start`.

    The C++ and Lean entry points each support forward and reverse substitution.
    `F` is the type of the accessor `get(i)`. The C++ callers return a reference to an
    element of an `expr` array. The Lean callers use `TO_REF` to borrow an element of
    an `Array Expr`. The range variants pass a slice of that array to the same code.

    Under `offset` binders, variable `#(start + offset + j)` is replaced by `subst(j)`
    lifted by `offset`, for `0 <= j < n`. The template parameter `reverse` selects
    `get(n - j - 1)` instead of `get(j)`. Only the forward C++ entry point takes a
    starting index. For the other callers, the default `Start` encodes zero in the
    type so it remains a compile-time constant inside the recursive callbacks.

    `replace_tpl` runs the second lambda (`skip`) before consulting the cache. It can
    return the input unchanged or borrow the answer directly from the substitution
    array. We can borrow `subst(j)` when `offset` is zero or the argument has no
    loose bound variables, since lifting has no effect in either case.

    For example, take `fun x => f #1 #1` with `start = 0`. If the argument is `17`,
    both occurrences of `#1` can reuse the same `17` directly. If the argument is
    `#0`, we must lift it to `#1` to avoid capture by `x`. In this case `skip` returns
    `nullptr`. The first lambda performs the lift, and the traversal can cache the
    result if the two occurrences share the same node. */
template<bool reverse, typename F, typename Start = std::integral_constant<unsigned, 0>>
static expr instantiate_core(expr const & a, size_t n, F const & get, Start start = {}) {
    auto subst = [=](unsigned j) -> expr const & { return get(reverse ? n - j - 1 : j); };
    return replace_tpl(a, [=](expr const & m, unsigned offset) -> optional<expr> {
            if (!is_bvar(m)) return none_expr();
            // A bound variable's range is its index plus one. The skip test ensures idx >= start + offset.
            unsigned idx = get_loose_bvar_range(m) - 1;
            lean_assert(bvar_idx(m) == idx && idx >= start + offset);
            unsigned j = idx - (start + offset);
            if (j < n)
                return some_expr(lift_loose_bvars(subst(j), offset));
            return some_expr(mk_bvar(idx - n));
        }, true, [=](expr const & m, unsigned offset) -> expr const * {
            // Each child adds at most one to a cutoff strictly below its parent's 20-bit range.
            // See the [cutoff proof](../../tests/elab/shiftLooseBVarsBounds.lean).
            unsigned first = start + offset;
            unsigned range = get_loose_bvar_range(m);
            if (first >= range) return &m;
            if (is_bvar(m)) {
                unsigned j = range - 1 - first;
                if (j < n) {
                    expr const & v = subst(j);
                    if (offset == 0 || !has_loose_bvars(v)) return &v;
                }
            }
            return nullptr;
        });
}

expr instantiate(expr const & a, size_t start, size_t n, expr const * subst) {
    if (start >= get_loose_bvar_range(a) || n == 0)
        return a;
    return instantiate_core<false>(a, n, [=](size_t i) -> expr const & { return subst[i]; },
                                   static_cast<unsigned>(start));
}

expr instantiate(expr const & e, size_t n, expr const * s) { return instantiate(e, 0, n, s); }
expr instantiate(expr const & e, size_t i, expr const & s) { return instantiate(e, i, 1, &s); }
expr instantiate(expr const & e, expr const & s) { return instantiate(e, 0, s); }

extern "C" LEAN_EXPORT object * lean_expr_instantiate1(object * a0, object * e0) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a)) {
        lean_inc(a0);
        return a0;
    }
    expr const & e = reinterpret_cast<expr const &>(e0);
    expr r = instantiate(a, 1, &e);
    return r.steal();
}

static object * lean_expr_instantiate_core(b_obj_arg a0, size_t n, object** subst) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a) || n == 0) {
        lean_inc(a0);
        return a0;
    }
    expr r = instantiate_core<false>(a, n, [=](size_t i) -> expr const & {
        return TO_REF(expr, subst[i]);
    });
    return r.steal();
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate(b_obj_arg a, b_obj_arg subst) {
    return lean_expr_instantiate_core(a, lean_array_size(subst), lean_array_cptr(subst));
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_range(b_obj_arg a, b_obj_arg begin, b_obj_arg end, b_obj_arg subst) {
    if (!lean_is_scalar(begin) || !lean_is_scalar(end)) {
        lean_internal_panic("invalid range for Expr.instantiateRange");
    } else {
        usize sz = lean_array_size(subst);
        usize b  = lean_unbox(begin);
        usize e  = lean_unbox(end);
        if (b > e || e > sz) {
            lean_internal_panic("invalid range for Expr.instantiateRange");
        }
        return lean_expr_instantiate_core(a, e - b, lean_array_cptr(subst) + b);
    }
}

expr instantiate_rev(expr const & a, size_t n, expr const * subst) {
    if (!has_loose_bvars(a) || n == 0)
        return a;
    return instantiate_core<true>(a, n, [=](size_t i) -> expr const & { return subst[i]; });
}

static object * lean_expr_instantiate_rev_core(object * a0, size_t n, object ** subst) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a) || n == 0) {
        lean_inc(a0);
        return a0;
    }
    expr r = instantiate_core<true>(a, n, [=](size_t i) -> expr const & {
        return TO_REF(expr, subst[i]);
    });
    return r.steal();
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_rev(b_obj_arg a, b_obj_arg subst) {
    return lean_expr_instantiate_rev_core(a, lean_array_size(subst), lean_array_cptr(subst));
}

extern "C" LEAN_EXPORT object * lean_expr_instantiate_rev_range(b_obj_arg a, b_obj_arg begin, b_obj_arg end, b_obj_arg subst) {
    if (!lean_is_scalar(begin) || !lean_is_scalar(end)) {
        lean_internal_panic("invalid range for Expr.instantiateRevRange");
    } else {
        usize sz = lean_array_size(subst);
        usize b  = lean_unbox(begin);
        usize e  = lean_unbox(end);
        if (b > e || e > sz) {
            lean_internal_panic("invalid range for Expr.instantiateRevRange");
        }
        return lean_expr_instantiate_rev_core(a, e - b, lean_array_cptr(subst) + b);
    }
}

static expr apply_beta_rec(expr const & e, size_t i, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
    if (is_lambda(e)) {
        if (i + 1 < num_rev_args) {
            return apply_beta_rec(binding_body(e), i+1, num_rev_args, rev_args, preserve_data, zeta);
        } else {
            return instantiate(binding_body(e), num_rev_args, rev_args);
        }
    } else if (is_let(e)) {
        if (zeta && i < num_rev_args) {
            return apply_beta_rec(instantiate(let_body(e), let_value(e)), i, num_rev_args, rev_args, preserve_data, zeta);
        } else {
            size_t n = num_rev_args - i;
            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
        }
    } else if (is_mdata(e)) {
        if (preserve_data) {
            size_t n = num_rev_args - i;
            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
        } else {
            return apply_beta_rec(mdata_expr(e), i, num_rev_args, rev_args, preserve_data, zeta);
        }
    } else {
        size_t n = num_rev_args - i;
        return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);
    }
}

expr apply_beta(expr const & f, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
    if (num_rev_args == 0) return f;
    return apply_beta_rec(f, 0, num_rev_args, rev_args, preserve_data, zeta);
}

class instantiate_beta_rev_fn {
    replace_cache    m_cache;
    size_t           m_n;
    object * const * m_subst;

    expr save_result(expr const & e, unsigned offset, expr r, bool shared) {
        if (shared) {
            m_cache.insert_new(e.raw(), offset, r);
        }
        return r;
    }

    expr visit_bvar(expr const & m, unsigned offset) const {
        unsigned idx = get_loose_bvar_range(m) - 1;
        lean_assert(bvar_idx(m) == idx && idx >= offset);
        unsigned j = idx - offset;
        if (j >= m_n)
            return mk_bvar(idx - m_n);
        return lift_loose_bvars(TO_REF(expr, m_subst[m_n - j - 1]), offset);
    }

    expr visit(expr const & e, unsigned offset, bool reduce_head = true) {
        if (offset >= get_loose_bvar_range(e))
            return e;
        if (is_bvar(e))
            return visit_bvar(e, offset);
        bool shared = false;
        if (!is_likely_unshared(e)) {
            if (lean_object * cached = m_cache.find(e.raw(), offset))
                return retain_expr(cached);
            shared = true;
        }
        switch (e.kind()) {
        case expr_kind::BVar:
            lean_unreachable();
        case expr_kind::Const: case expr_kind::FVar:
        case expr_kind::MVar:  case expr_kind::Sort:
        case expr_kind::Lit:
            return e;
        case expr_kind::MData:
            return save_result(e, offset, update_mdata(e, visit(mdata_expr(e), offset)), shared);
        case expr_kind::Proj:
            return save_result(e, offset, update_proj(e, visit(proj_expr(e), offset)), shared);
        case expr_kind::Pi: case expr_kind::Lambda: {
            expr new_d = visit(binding_domain(e), offset);
            expr new_b = visit(binding_body(e), offset + 1);
            return save_result(e, offset, update_binding(e, std::move(new_d), std::move(new_b)), shared);
        }
        case expr_kind::Let: {
            expr new_t = visit(let_type(e), offset);
            expr new_v = visit(let_value(e), offset);
            expr new_b = visit(let_body(e), offset + 1);
            return save_result(e, offset, update_let(e, std::move(new_t), std::move(new_v), std::move(new_b)), shared);
        }
        case expr_kind::App: {
            if (reduce_head && is_bvar(get_app_fn(e))) {
                buffer<expr> rev_args;
                expr new_head = visit(get_app_rev_args(e, rev_args), offset);
                for (expr & arg : rev_args) {
                    arg = visit(arg, offset);
                }
                expr r = apply_beta(new_head, rev_args.size(), rev_args.data(), false, false);
                return save_result(e, offset, std::move(r), shared);
            } else {
                expr new_f = visit(app_fn(e), offset, false);
                expr new_a = visit(app_arg(e), offset);
                return save_result(e, offset, update_app(e, std::move(new_f), std::move(new_a)), shared);
            }
        }
        }
        lean_unreachable();
    }

public:
    instantiate_beta_rev_fn(size_t n, object * const * subst):
        m_n(n),
        m_subst(subst) {}
    expr operator()(expr const & e) { return visit(e, 0); }
};

extern "C" LEAN_EXPORT object * lean_expr_instantiate_beta_rev_range(b_obj_arg a0, b_obj_arg begin, b_obj_arg end, b_obj_arg subst) {
    if (!lean_is_scalar(begin) || !lean_is_scalar(end)) {
        lean_internal_panic("invalid range for Expr.instantiateBetaRevRange");
    }
    expr const & a = TO_REF(expr, a0);
    usize b = lean_unbox(begin);
    usize e = lean_unbox(end);
    if (!has_loose_bvars(a) || e <= b) {
        lean_inc(a0);
        return a0;
    }
    usize sz = lean_array_size(subst);
    if (e > sz) {
        lean_internal_panic("invalid range for Expr.instantiateBetaRevRange");
    }
    size_t n = e - b;
    object ** s = lean_array_cptr(subst) + b;
    bool has_lam = false;
    for (size_t i = 0; i < n; ++i) {
        object * curr = s[i];
        while (expr_kind_core(curr) == expr_kind::MData) {
            curr = lean_ctor_get(curr, 1);
        }
        if (expr_kind_core(curr) == expr_kind::Lambda) {
            has_lam = true;
            break;
        }
    }
    if (!has_lam) {
        return lean_expr_instantiate_rev_core(a0, n, s);
    }
    expr r = instantiate_beta_rev_fn(n, s)(a);
    return r.steal();
}

expr cheap_beta_reduce(expr const & e) {
    if (!is_app(e)) return e;
    expr const * fn = &e;
    size_t n = 0;
    do {
        ++n;
        fn = &app_fn(*fn);
    } while (is_app(*fn));
    if (!is_lambda(*fn)) return e;
    size_t remaining = n;
    do {
        --remaining;
        fn = &binding_body(*fn);
    } while (remaining && is_lambda(*fn));
    if (has_loose_bvars(*fn) && !is_bvar(*fn)) return e;

    /* We can borrow the head and the lambda bodies from `e` and wait until we know
       reduction succeeds before collecting any arguments. For example, in
       `(fun x y z => y) a b c d e` we have consumed three arguments and `remaining` is 2.
       Walking the application spine from the outside in gives us

           e  d  |  c   b   a
                 |  #0  #1  #2

       Save just the extra arguments `[e, d]` for `mk_rev_app`. The consumed arguments
       are now in de Bruijn order, so for `y` (#1) we follow `app_fn` once and take
       `app_arg` to get `b`. Reapplying the extra arguments gives `b d e`. A body with
       no loose bound variables needs no lookup at all. */
    expr const * app = &e;
    buffer<expr> args;
    for (size_t i = 0; i < remaining; ++i) {
        args.push_back(app_arg(*app));
        app = &app_fn(*app);
    }
    if (is_bvar(*fn)) {
        lean_assert(bvar_idx(*fn) < n - remaining);
        size_t idx = bvar_idx(*fn).get_small_value();
        for (size_t i = 0; i < idx; ++i) app = &app_fn(*app);
        fn = &app_arg(*app);
    }
    return mk_rev_app(*fn, remaining, args.data());
}

template<typename F>
class instantiate_level_params_fn {
    F m_instantiate;

    // Both lists live as long as the input and output expressions, respectively.
    lean_object * m_last_levels = nullptr;
    lean_object * m_last_result = nullptr;
    lean_object * m_previous_levels = nullptr;
    lean_object * m_previous_result = nullptr;

    // Keep the level buffer out of the recursive traversal's stack frame.
    __attribute__((noinline))
    levels instantiate_levels(levels const & ls) {
        return map_reuse(ls, m_instantiate);
    }

    expr instantiate_const(expr const & e) {
        levels const & ls = const_levels(e);
        if (ls.raw() == m_last_levels)
            return update_const(e, levels(m_last_result, true));
        if (ls.raw() == m_previous_levels)
            return update_const(e, levels(m_previous_result, true));
        levels r = instantiate_levels(ls);
        m_previous_levels = m_last_levels;
        m_previous_result = m_last_result;
        m_last_levels = ls.raw();
        m_last_result = r.raw();
        return update_const(e, std::move(r));
    }

public:
    explicit instantiate_level_params_fn(F f):m_instantiate(f) {}
    expr operator()(expr const & e) && {
        return replace_unscoped(e, [&](expr const & m) -> optional<expr> {
            if (is_const(m))
                return some_expr(instantiate_const(m));
            if (is_sort(m))
                return some_expr(update_sort(m, m_instantiate(sort_level(m))));
            return none_expr();
        }, [](expr const & m, unsigned) { return !has_param_univ(m); });
    }
};

static expr instantiate_lparams_core(expr const & e, names const & lps, levels const & ls) {
    return instantiate_level_params_fn([&](level const & l) { return instantiate(l, lps, ls); })(e);
}

extern "C" LEAN_EXPORT obj_res lean_expr_instantiate_level_params(b_obj_arg e, b_obj_arg ps, b_obj_arg us) {
    expr const & a = TO_REF(expr, e);
    if (!has_param_univ(a))
        return a.to_obj_arg();
    return instantiate_lparams_core(a, TO_REF(names, ps), TO_REF(levels, us)).steal();
}

/* Return true if `ls` are the parameters `lps`. */
static bool is_identity_subst(names const & lps, levels const & ls) {
    names const * ps = &lps;
    levels const * us = &ls;
    while (!is_nil(*ps) && !is_nil(*us)) {
        level const & u = head(*us);
        if (!is_param(u) || param_id(u) != head(*ps))
            return false;
        ps = &tail(*ps);
        us = &tail(*us);
    }
    return is_nil(*ps) && is_nil(*us);
}

expr instantiate_lparams(expr const & e, names const & lps, levels const & ls) {
    // Declarations with the same parameter names often use each other at their own parameters.
    if (!has_param_univ(e) || is_identity_subst(lps, ls))
        return e;
    return instantiate_lparams_core(e, lps, ls);
}

expr instantiate_type_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateTypeLevelParams");
    if (is_nil(ls) || !has_param_univ(info.get_type()))
        return info.get_type();
    return instantiate_lparams(info.get_type(), info.get_lparams(), ls);
}

expr instantiate_value_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateValueLevelParams");
    if (!info.has_value())
        lean_internal_panic("definition/theorem expected at instantiateValueLevelParams");
    if (is_nil(ls) || !has_param_univ(info.get_value()))
        return info.get_value();
    return instantiate_lparams(info.get_value(), info.get_lparams(), ls);
}

extern "C" LEAN_EXPORT obj_res lean_expr_instantiate_lparams_array(b_obj_arg e_obj, b_obj_arg ps_arr, b_obj_arg ls_arr) {
    expr const & e = TO_REF(expr, e_obj);
    size_t n_ps = lean_array_size(ps_arr);
    size_t n_ls = lean_array_size(ls_arr);
    size_t n = std::min(n_ps, n_ls);
    if (n == 0 || !has_param_univ(e)) {
        lean_inc(e_obj);
        return e_obj;
    }
    auto ps = lean_array_cptr(ps_arr);
    auto ls = lean_array_cptr(ls_arr);
    return instantiate_level_params_fn([=](level const & l) { return instantiate(l, n, ps, ls); })(e).steal();
}

}
