/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <limits>
#include "kernel/replace_fn.h"
#include "kernel/declaration.h"
#include "kernel/kernel_exception.h"
#include "kernel/instantiate.h"

namespace lean {

struct instantiate_policy {
    static constexpr bool only_atomic = true;
    unsigned     m_s;
    size_t       m_n;
    expr const * m_subst;
    bool should_return_self(expr const & m, unsigned offset) const {
        unsigned s1 = m_s + offset;
        return s1 < m_s || s1 >= get_loose_bvar_range(m);
    }
    expr visit_atomic(expr const & m, unsigned offset) const {
        if (is_bvar(m)) {
            nat const & vidx = bvar_idx(m);
            unsigned s1 = m_s + offset;
            if (vidx.is_small()) {
                size_t idx = vidx.get_small_value();
                if (idx >= s1) {
                    size_t h = s1 + m_n;
                    if (h < s1 || idx < h) {
                        return lift_loose_bvars(m_subst[idx - s1], offset);
                    } else {
                        return mk_bvar(nat::of_size_t(idx - m_n));
                    }
                }
            } else if (vidx >= s1) {
                size_t h = s1 + m_n;
                if (h < s1 || vidx < h) {
                    return lift_loose_bvars(m_subst[vidx.get_small_value() - s1], offset);
                } else {
                    return mk_bvar(vidx - nat(m_n));
                }
            }
        }
        return m;
    }
    optional<expr> visit(expr const &, unsigned) const { return none_expr(); }
};

expr instantiate(expr const & a, size_t start, size_t n, expr const * subst) {
    if (start >= get_loose_bvar_range(a) || n == 0)
        return a;
    return replace_custom(a, instantiate_policy{static_cast<unsigned>(start), n, subst});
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

struct instantiate_raw_policy {
    static constexpr bool only_atomic = true;
    size_t    m_n;
    object ** m_subst;
    bool should_return_self(expr const & m, unsigned offset) const {
        return offset >= get_loose_bvar_range(m);
    }
    expr visit_atomic(expr const & m, unsigned offset) const {
        if (is_bvar(m)) {
            nat const & vidx = bvar_idx(m);
            if (vidx.is_small()) {
                size_t idx = vidx.get_small_value();
                if (idx >= offset) {
                    size_t h = offset + m_n;
                    if (h < offset || idx < h) {
                        object * v = m_subst[idx - offset];
                        return lift_loose_bvars(TO_REF(expr, v), offset);
                    } else {
                        return mk_bvar(nat::of_size_t(idx - m_n));
                    }
                }
            } else if (vidx >= offset) {
                size_t h = offset + m_n;
                if (h < offset) {
                    object * v = m_subst[vidx.get_small_value() - offset];
                    return lift_loose_bvars(TO_REF(expr, v), offset);
                } else {
                    return mk_bvar(vidx - nat::of_size_t(m_n));
                }
            }
        }
        return m;
    }
    optional<expr> visit(expr const &, unsigned) const { return none_expr(); }
};

static object * lean_expr_instantiate_core(b_obj_arg a0, size_t n, object** subst) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a) || n == 0) {
        lean_inc(a0);
        return a0;
    }
    expr r = replace_custom(a, instantiate_raw_policy{n, subst});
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

struct instantiate_rev_policy {
    static constexpr bool only_atomic = true;
    size_t       m_n;
    expr const * m_subst;
    bool should_return_self(expr const & m, unsigned offset) const {
        return offset >= get_loose_bvar_range(m);
    }
    expr visit_atomic(expr const & m, unsigned offset) const {
        if (is_bvar(m)) {
            nat const & vidx = bvar_idx(m);
            if (vidx.is_small()) {
                size_t idx = vidx.get_small_value();
                if (idx >= offset) {
                    size_t h = offset + m_n;
                    if (h < offset || idx < h) {
                        return lift_loose_bvars(m_subst[m_n - (idx - offset) - 1], offset);
                    } else {
                        return mk_bvar(nat::of_size_t(idx - m_n));
                    }
                }
            } else if (vidx >= offset) {
                size_t h = offset + m_n;
                if (h < offset) {
                    return lift_loose_bvars(m_subst[m_n - (vidx.get_small_value() - offset) - 1], offset);
                } else {
                    return mk_bvar(vidx - nat(m_n));
                }
            }
        }
        return m;
    }
    optional<expr> visit(expr const &, unsigned) const { return none_expr(); }
};

expr instantiate_rev(expr const & a, size_t n, expr const * subst) {
    if (!has_loose_bvars(a) || n == 0)
        return a;
    return replace_custom(a, instantiate_rev_policy{n, subst});
}

struct instantiate_rev_raw_policy {
    static constexpr bool only_atomic = true;
    size_t    m_n;
    object ** m_subst;
    bool should_return_self(expr const & m, unsigned offset) const {
        return offset >= get_loose_bvar_range(m);
    }
    expr visit_atomic(expr const & m, unsigned offset) const {
        if (is_bvar(m)) {
            nat const & vidx = bvar_idx(m);
            if (vidx.is_small()) {
                size_t idx = vidx.get_small_value();
                if (idx >= offset) {
                    size_t h = offset + m_n;
                    if (h < offset || idx < h) {
                        object * v = m_subst[m_n - (idx - offset) - 1];
                        return lift_loose_bvars(TO_REF(expr, v), offset);
                    } else {
                        return mk_bvar(nat::of_size_t(idx - m_n));
                    }
                }
            } else if (vidx >= offset) {
                size_t h = offset + m_n;
                if (h < offset) {
                    object * v = m_subst[m_n - (vidx.get_small_value() - offset) - 1];
                    return lift_loose_bvars(TO_REF(expr, v), offset);
                } else {
                    return mk_bvar(vidx - nat::of_size_t(m_n));
                }
            }
        }
        return m;
    }
    optional<expr> visit(expr const &, unsigned) const { return none_expr(); }
};

static object * lean_expr_instantiate_rev_core(object * a0, size_t n, object ** subst) {
    expr const & a = reinterpret_cast<expr const &>(a0);
    if (!has_loose_bvars(a) || n == 0) {
        lean_inc(a0);
        return a0;
    }
    expr r = replace_custom(a, instantiate_rev_raw_policy{n, subst});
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

static expr apply_beta_rec(expr e, size_t i, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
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

expr apply_beta(expr f, size_t num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {
    if (num_rev_args == 0) return f;
    return apply_beta_rec(f, 0, num_rev_args, rev_args, preserve_data, zeta);
}

class instantiate_beta_rev_fn {
    replace_cache &  m_cache;
    size_t           m_n;
    object * const * m_subst;
    uint32_t         m_epoch;

    expr save_result(expr const & e, unsigned offset, expr r, bool shared) {
        if (shared) {
            m_cache.insert(e.raw(), offset, m_epoch, r.raw());
        }
        return r;
    }

    expr visit_bvar(expr const & m, unsigned offset) const {
        nat const & vidx = bvar_idx(m);
        if (vidx.is_small()) {
            size_t idx = vidx.get_small_value();
            if (idx >= offset) {
                size_t h = offset + m_n;
                if (h < offset || idx < h) {
                    object * v = m_subst[m_n - (idx - offset) - 1];
                    return lift_loose_bvars(TO_REF(expr, v), offset);
                } else {
                    return mk_bvar(nat::of_size_t(idx - m_n));
                }
            }
        } else if (vidx >= offset) {
            size_t h = offset + m_n;
            if (h < offset) {
                object * v = m_subst[m_n - (vidx.get_small_value() - offset) - 1];
                return lift_loose_bvars(TO_REF(expr, v), offset);
            } else {
                return mk_bvar(vidx - nat::of_size_t(m_n));
            }
        }
        return m;
    }

    expr visit_without_beta(expr const & e, unsigned offset) {
        if (offset >= get_loose_bvar_range(e))
            return e;
        if (is_app(e)) {
            bool shared = false;
            if (!is_likely_unshared(e)) {
                if (lean_object * cached = m_cache.find(e.raw(), offset, m_epoch))
                    return expr(cached, true);
                shared = true;
            }
            expr new_f = visit_without_beta(app_fn(e), offset);
            expr new_a = visit(app_arg(e), offset);
            return save_result(e, offset, update_app(e, new_f, new_a), shared);
        } else {
            return visit(e, offset);
        }
    }

    expr visit(expr const & e, unsigned offset) {
        if (offset >= get_loose_bvar_range(e))
            return e;
        if (is_bvar(e))
            return visit_bvar(e, offset);
        bool shared = false;
        if (!is_likely_unshared(e)) {
            if (lean_object * cached = m_cache.find(e.raw(), offset, m_epoch))
                return expr(cached, true);
            shared = true;
        }
        switch (e.kind()) {
        case expr_kind::BVar:
            lean_unreachable();
        case expr_kind::Const: case expr_kind::FVar:
        case expr_kind::MVar:  case expr_kind::Sort:
        case expr_kind::Lit:
            return e;
        case expr_kind::MData: {
            expr new_e = visit(mdata_expr(e), offset);
            return save_result(e, offset, update_mdata(e, new_e), shared);
        }
        case expr_kind::Proj: {
            expr new_e = visit(proj_expr(e), offset);
            return save_result(e, offset, update_proj(e, new_e), shared);
        }
        case expr_kind::Pi: case expr_kind::Lambda: {
            expr new_d = visit(binding_domain(e), offset);
            expr new_b = visit(binding_body(e), offset + 1);
            return save_result(e, offset, update_binding(e, new_d, new_b), shared);
        }
        case expr_kind::Let: {
            expr new_t = visit(let_type(e), offset);
            expr new_v = visit(let_value(e), offset);
            expr new_b = visit(let_body(e), offset + 1);
            return save_result(e, offset, update_let(e, new_t, new_v, new_b), shared);
        }
        case expr_kind::App: {
            expr const & head = get_app_fn(e);
            if (is_bvar(head)) {
                expr new_head = visit(head, offset);
                buffer<expr> rev_args;
                get_app_rev_args(e, rev_args);
                for (expr & arg : rev_args) {
                    arg = visit(arg, offset);
                }
                expr r = apply_beta(new_head, rev_args.size(), rev_args.data(), false, false);
                return save_result(e, offset, std::move(r), shared);
            } else {
                expr new_f = visit_without_beta(app_fn(e), offset);
                expr new_a = visit(app_arg(e), offset);
                return save_result(e, offset, update_app(e, new_f, new_a), shared);
            }
        }
        }
        lean_unreachable();
    }

public:
    instantiate_beta_rev_fn(size_t n, object * const * subst):
        m_cache(get_thread_replace_cache()),
        m_n(n),
        m_subst(subst),
        m_epoch(m_cache.enter()) {}
    ~instantiate_beta_rev_fn() {
        m_cache.leave();
    }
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
    expr fn = get_app_fn(e);
    if (!is_lambda(fn)) return e;
    buffer<expr> args;
    get_app_args(e, args);
    size_t i = 0;
    while (is_lambda(fn) && i < args.size()) {
        i++;
        fn = binding_body(fn);
    }
    if (!has_loose_bvars(fn)) {
        return mk_app(fn, args.size() - i, args.data() + i);
    } else if (is_bvar(fn)) {
        lean_assert(bvar_idx(fn) < i);
        return mk_app(args[i - bvar_idx(fn).get_small_value() - 1], args.size() - i, args.data() + i);
    } else {
        return e;
    }
}

struct instantiate_lparams_policy {
    static constexpr bool only_atomic = false;
    names const &  m_lps;
    levels const & m_ls;
    bool should_return_self(expr const & e, unsigned) const {
        return !has_param_univ(e);
    }
    expr visit_atomic(expr const & e, unsigned) const { return e; }
    optional<expr> visit(expr const & e, unsigned) const {
        if (is_constant(e)) {
            return some_expr(update_constant(e, map_reuse(const_levels(e), [&](level const & l) { return instantiate(l, m_lps, m_ls); })));
        } else if (is_sort(e)) {
            return some_expr(update_sort(e, instantiate(sort_level(e), m_lps, m_ls)));
        } else {
            return none_expr();
        }
    }
};

struct lparams_cache {
    static constexpr size_t CAPACITY = 16384;
    static constexpr size_t MASK = CAPACITY - 1;
    struct slot {
        lean_object * m_expr;
        lean_object * m_lps;
        lean_object * m_ls;
        lean_object * m_res;
    };
    slot m_slots[CAPACITY];

    ~lparams_cache() {
        for (size_t i = 0; i < CAPACITY; ++i) {
            if (m_slots[i].m_expr) lean_dec(m_slots[i].m_expr);
            if (m_slots[i].m_lps)  lean_dec(m_slots[i].m_lps);
            if (m_slots[i].m_ls)   lean_dec(m_slots[i].m_ls);
            if (m_slots[i].m_res)  lean_dec(m_slots[i].m_res);
        }
    }

    static unsigned hash_levels(levels const & ls) {
        unsigned h = 23;
        levels const * it = &ls;
        while (!is_nil(*it)) {
            h = hash(h, head(*it).hash());
            it = &tail(*it);
        }
        return h;
    }

    static bool eq_levels(lean_object * a_raw, levels const & b) {
        if (a_raw == b.raw()) return true;
        levels const & a = TO_REF(levels, a_raw);
        levels const * it1 = &a;
        levels const * it2 = &b;
        while (!is_nil(*it1) && !is_nil(*it2)) {
            if (!is_eqp(head(*it1), head(*it2)) && head(*it1) != head(*it2))
                return false;
            it1 = &tail(*it1);
            it2 = &tail(*it2);
        }
        return is_nil(*it1) && is_nil(*it2);
    }

    lean_object * find(expr const & e, names const & lps, levels const & ls, unsigned h) const {
        size_t idx = h & MASK;
        for (unsigned i = 0; i < 2; ++i) {
            slot const & s = m_slots[(idx + i) & MASK];
            if (s.m_expr == e.raw() && s.m_lps == lps.raw() && eq_levels(s.m_ls, ls)) {
                return s.m_res;
            }
        }
        return nullptr;
    }

    void insert(expr const & e, names const & lps, levels const & ls, expr const & res, unsigned h) {
        size_t idx = h & MASK;
        size_t target = (m_slots[idx].m_expr == nullptr) ? idx : ((idx + 1) & MASK);
        slot & s = m_slots[target];
        lean_inc(e.raw());
        lean_inc(lps.raw());
        lean_inc(ls.raw());
        lean_inc(res.raw());
        if (s.m_expr) lean_dec(s.m_expr);
        if (s.m_lps)  lean_dec(s.m_lps);
        if (s.m_ls)   lean_dec(s.m_ls);
        if (s.m_res)  lean_dec(s.m_res);
        s.m_expr = e.raw();
        s.m_lps  = lps.raw();
        s.m_ls   = ls.raw();
        s.m_res  = res.raw();
    }
};

static thread_local lparams_cache g_lparams_cache;

expr instantiate_lparams(expr const & e, names const & lps, levels const & ls) {
    if (!has_param_univ(e))
        return e;
    return replace_custom(e, instantiate_lparams_policy{lps, ls});
}

static expr instantiate_lparams_cached(expr const & e, names const & lps, levels const & ls) {
    unsigned h = hash(static_cast<unsigned>((uintptr_t)e.raw() >> 3), lparams_cache::hash_levels(ls));
    if (lean_object * cached = g_lparams_cache.find(e, lps, ls, h)) {
        return expr(cached, true);
    }
    kernel_arena_pause_scope pause;
    expr res = replace_custom(e, instantiate_lparams_policy{lps, ls});
    g_lparams_cache.insert(e, lps, ls, res, h);
    return res;
}

expr instantiate_type_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateTypeLevelParams");
    if (is_nil(ls) || !has_param_univ(info.get_type()))
        return info.get_type();
    return instantiate_lparams_cached(info.get_type(), info.get_lparams(), ls);
}

expr instantiate_value_lparams(constant_info const & info, levels const & ls) {
    if (info.get_num_lparams() != length(ls))
        lean_internal_panic("#universes mismatch at instantiateValueLevelParams");
    if (!info.has_value())
        lean_internal_panic("definition/theorem expected at instantiateValueLevelParams");
    if (is_nil(ls) || !has_param_univ(info.get_value()))
        return info.get_value();
    return instantiate_lparams_cached(info.get_value(), info.get_lparams(), ls);
}

extern "C" LEAN_EXPORT obj_res lean_expr_instantiate_lparams(b_obj_arg e_obj, b_obj_arg lps_obj, b_obj_arg ls_obj) {
    expr const & e = TO_REF(expr, e_obj);
    names const & lps = TO_REF(names, lps_obj);
    levels const & ls = TO_REF(levels, ls_obj);
    if (is_nil(lps) || is_nil(ls) || !has_param_univ(e)) {
        lean_inc(e_obj);
        return e_obj;
    }
    return instantiate_lparams_cached(e, lps, ls).steal();
}

struct instantiate_lparams_array_policy {
    static constexpr bool only_atomic = false;
    size_t           m_n;
    object * const * m_ps;
    object * const * m_ls;
    bool should_return_self(expr const & e, unsigned) const {
        return !has_param_univ(e);
    }
    expr visit_atomic(expr const & e, unsigned) const { return e; }
    optional<expr> visit(expr const & e, unsigned) const {
        if (is_constant(e)) {
            return some_expr(update_constant(e, map_reuse(const_levels(e), [&](level const & l) { return instantiate(l, m_n, m_ps, m_ls); })));
        } else if (is_sort(e)) {
            return some_expr(update_sort(e, instantiate(sort_level(e), m_n, m_ps, m_ls)));
        } else {
            return none_expr();
        }
    }
};

extern "C" LEAN_EXPORT obj_res lean_expr_instantiate_lparams_array(b_obj_arg e_obj, b_obj_arg ps_arr, b_obj_arg ls_arr) {
    expr const & e = TO_REF(expr, e_obj);
    size_t n_ps = lean_array_size(ps_arr);
    size_t n_ls = lean_array_size(ls_arr);
    size_t n = std::min(n_ps, n_ls);
    if (n == 0 || !has_param_univ(e)) {
        lean_inc(e_obj);
        return e_obj;
    }
    kernel_arena_pause_scope pause;
    expr res = replace_custom(e, instantiate_lparams_array_policy{n, lean_array_cptr(ps_arr), lean_array_cptr(ls_arr)});
    return res.steal();
}

}
