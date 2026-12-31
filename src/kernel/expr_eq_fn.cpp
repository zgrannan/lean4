/*
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <vector>
#include <cstring>
#include <memory>
#include "runtime/alloc.h"
#include "runtime/interrupt.h"
#include "runtime/thread.h"
#include "kernel/expr.h"
#include "kernel/expr_sets.h"
#include "kernel/ptr_pair_set.h"
#include "util/alloc.h"

namespace lean {

struct expr_eq_slot {
    lean_object * a;
    lean_object * b;
    uint32_t      epoch;
};

static inline size_t expr_eq_hash(lean_object * a, lean_object * b) {
    uint64_t h = (static_cast<uint64_t>(reinterpret_cast<uintptr_t>(a)) >> 3)
               ^ ((static_cast<uint64_t>(reinterpret_cast<uintptr_t>(b)) >> 3) * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    return static_cast<size_t>(h);
}

struct expr_eq_tls_cache {
    static constexpr size_t CAPACITY = 16384;
    static constexpr size_t MASK = CAPACITY - 1;
    static constexpr size_t MAX_LOAD = CAPACITY / 2;

    expr_eq_slot m_slots[CAPACITY];
    uint32_t     m_epoch = 0;
    bool         m_in_use = false;

    uint32_t acquire() {
        if (LEAN_UNLIKELY(m_epoch > 0xFFFF0000u)) {
            std::memset(m_slots, 0, sizeof(m_slots));
            m_epoch = 0;
        }
        m_in_use = true;
        return ++m_epoch;
    }

    void release() {
        m_in_use = false;
    }
};

static thread_local expr_eq_tls_cache g_expr_eq_cache;

class expr_eq_visited {
    expr_eq_slot *            m_slots = nullptr;
    size_t                    m_mask = 0;
    size_t                    m_count = 0;
    size_t                    m_max_load = 0;
    uint32_t                  m_epoch = 0;
    bool                      m_owns_tls = false;
    std::vector<expr_eq_slot> m_dyn;

    void grow(size_t new_cap) {
        std::vector<expr_eq_slot> next(new_cap, expr_eq_slot{nullptr, nullptr, 0});
        size_t new_mask = new_cap - 1;
        if (m_slots) {
            size_t old_cap = m_mask + 1;
            uint32_t ep = m_epoch;
            for (size_t i = 0; i < old_cap; ++i) {
                expr_eq_slot const & s = m_slots[i];
                if (s.epoch == ep) {
                    size_t idx = expr_eq_hash(s.a, s.b) & new_mask;
                    while (next[idx].epoch != 0) idx = (idx + 1) & new_mask;
                    next[idx] = {s.a, s.b, 1};
                }
            }
            if (m_owns_tls) {
                g_expr_eq_cache.release();
                m_owns_tls = false;
            }
        }
        m_dyn = std::move(next);
        m_slots = m_dyn.data();
        m_mask = new_mask;
        m_max_load = new_cap / 2;
        m_epoch = 1;
    }

    void init() {
        if (LEAN_LIKELY(!g_expr_eq_cache.m_in_use)) {
            m_epoch = g_expr_eq_cache.acquire();
            m_slots = g_expr_eq_cache.m_slots;
            m_mask = expr_eq_tls_cache::MASK;
            m_max_load = expr_eq_tls_cache::MAX_LOAD;
            m_owns_tls = true;
        } else {
            grow(256);
        }
    }

public:
    ~expr_eq_visited() {
        if (m_owns_tls) g_expr_eq_cache.release();
    }

    bool check_and_insert(lean_object * a, lean_object * b) {
        if (LEAN_UNLIKELY(!m_slots)) init();
        size_t idx = expr_eq_hash(a, b) & m_mask;
        uint32_t ep = m_epoch;
        while (true) {
            expr_eq_slot & s = m_slots[idx];
            if (s.epoch != ep) {
                if (LEAN_UNLIKELY(m_count >= m_max_load)) {
                    grow((m_mask + 1) * 2);
                    return check_and_insert(a, b);
                }
                s.a = a;
                s.b = b;
                s.epoch = ep;
                ++m_count;
                return false;
            }
            if (s.a == a && s.b == b)
                return true;
            idx = (idx + 1) & m_mask;
        }
    }
};

/**
\brief Functional object for comparing expressions.

Remark if CompareBinderInfo is true, then functional object will also compare
binder information attached to lambda and Pi expressions
*/
template<bool CompareBinderInfo>
class expr_eq_fn {
    expr_eq_visited m_visited;
    size_t m_counter = 0;
    bool check_cache(expr const & a, expr const & b) {
        if (!is_shared(a) || !is_shared(b))
            return false;
        return m_visited.check_and_insert(a.raw(), b.raw());
    }
    bool apply(expr const & a, expr const & b) {
        if (is_eqp(a, b))          return true;
        if (hash(a) != hash(b))    return false;
        return apply_core(a, b, false);
    }
    bool apply_core(expr const & a, expr const & b, bool root) {
        if (a.kind() != b.kind())  return false;
        switch (a.kind()) {
        case expr_kind::BVar: return bvar_idx(a) == bvar_idx(b);
        case expr_kind::Lit:  return lit_value(a) == lit_value(b);
        case expr_kind::MVar: return mvar_name(a) == mvar_name(b);
        case expr_kind::FVar: return fvar_name(a) == fvar_name(b);
        case expr_kind::Sort: return sort_level(a) == sort_level(b);
        default: break;
        }
        if (!root && check_cache(a, b)) {
            return true;
        }
        /*
           We increase the number of heartbeats here because some code (e.g., `simp`) may spend a lot of time comparing
           `Expr`s (e.g., checking a cache with many collisions) without allocating any significant amount of memory.
           We use the counter to invoke `add_heartbeats` later. Reason: heartbeat is a thread local storage, and morexpensive to update.
         */
        m_counter++;
        switch (a.kind()) {
        case expr_kind::BVar:
        case expr_kind::Lit:
        case expr_kind::MVar:
        case expr_kind::FVar:
        case expr_kind::Sort:
            lean_unreachable(); // LCOV_EXCL_LINE
        case expr_kind::MData:
            return
                apply(mdata_expr(a), mdata_expr(b)) &&
                mdata_data(a) == mdata_data(b);
        case expr_kind::Proj:
            return
                apply(proj_expr(a), proj_expr(b)) &&
                proj_sname(a) == proj_sname(b) &&
                proj_idx(a) == proj_idx(b);
        case expr_kind::Const:
            return
                const_name(a) == const_name(b) &&
                compare(const_levels(a), const_levels(b), [](level const & l1, level const & l2) { return l1 == l2; });
        case expr_kind::App: {
            if (!apply(app_arg(a), app_arg(b))) return false;
            expr const * curr_a = &app_fn(a);
            expr const * curr_b = &app_fn(b);
            while (true) {
                if (is_eqp(*curr_a, *curr_b)) return true;
                if (!is_app(*curr_a)) break;
                if (!is_app(*curr_b)) return false;
                if (!apply(app_arg(*curr_a), app_arg(*curr_b))) return false;
                curr_a = &app_fn(*curr_a);
                curr_b = &app_fn(*curr_b);
            }
            return apply(*curr_a, *curr_b);
        }
        case expr_kind::Lambda: case expr_kind::Pi:
            return
                apply(binding_domain(a), binding_domain(b)) &&
                apply(binding_body(a), binding_body(b)) &&
                (!CompareBinderInfo || binding_name(a) == binding_name(b)) &&
                (!CompareBinderInfo || binding_info(a) == binding_info(b));
        case expr_kind::Let:
            return
                apply(let_type(a), let_type(b)) &&
                apply(let_value(a), let_value(b)) &&
                apply(let_body(a), let_body(b)) &&
                let_nondep(a) == let_nondep(b) &&
                (!CompareBinderInfo || let_name(a) == let_name(b));
        }
        lean_unreachable(); // LCOV_EXCL_LINE
    }
public:
    expr_eq_fn() {}
    ~expr_eq_fn() {
        if (m_counter > 0) add_heartbeats(m_counter);
    }
    // Keep the pair table out of the stack frame for trivial comparisons.
    __attribute__((noinline))
    static bool compare_root(expr const & a, expr const & b) {
        return expr_eq_fn().apply_core(a, b, true);
    }
};

bool is_equal(expr const & a, expr const & b, bool compare_binders) {
    if (is_eqp(a, b))          return true;
    if (hash(a) != hash(b))    return false;
    return compare_binders ? expr_eq_fn<true>::compare_root(a, b) : expr_eq_fn<false>::compare_root(a, b);
}

extern "C" LEAN_EXPORT uint8 lean_expr_eqv(b_obj_arg a_, b_obj_arg b_) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))          return true;
    if (hash(a) != hash(b))    return false;
    return expr_eq_fn<false>::compare_root(a, b);
}

extern "C" LEAN_EXPORT uint8 lean_expr_equal(b_obj_arg a_, b_obj_arg b_) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))          return true;
    if (hash(a) != hash(b))    return false;
    return expr_eq_fn<true>::compare_root(a, b);
}

template<bool CompareBinderInfo>
class budgeted_expr_eq_fn {
    ptr_pair_set m_cache;
    size_t const m_initial_budget;
    size_t m_remaining;
    bool m_exhausted = false;

    bool check_cache(expr const & a, expr const & b) {
        if (!is_shared(a) || !is_shared(b))
            return false;
        return !m_cache.insert(a.raw(), reinterpret_cast<uintptr_t>(b.raw()));
    }

    bool consume(size_t n = 1) {
        if (n > m_remaining) {
            m_exhausted = true;
            return false;
        }
        m_remaining -= n;
        return true;
    }

    bool charge_payload(object * o) {
        if (is_scalar(o)) return true;
        if (is_cnstr(o)) {
            unsigned n = cnstr_num_objs(o);
            if (!consume(n)) return false;
            for (unsigned i = 0; i < n; i++)
                if (!charge_payload(cnstr_get(o, i))) return false;
        } else if (is_array(o)) {
            size_t n = array_size(o);
            if (!consume(n)) return false;
            for (size_t i = 0; i < n; i++)
                if (!charge_payload(array_cptr(o)[i])) return false;
        } else if (is_string(o)) {
            return consume(string_size(o));
        } else if (is_sarray(o)) {
            // e.g. a big number literal
            return consume(lean_sarray_size(o));
        } else {
            m_exhausted = true;
            return false;
        }
        return true;
    }

    bool string_eq(string_ref const & s1, string_ref const & s2) {
        if (s1.raw() == s2.raw()) return true;
        size_t n = s1.num_bytes();
        if (n != s2.num_bytes()) return false;
        return consume(n) && s1 == s2;
    }

    bool byte_array_eq(byte_array_ref const & a1, byte_array_ref const & a2) {
        if (a1.raw() == a2.raw()) return true;
        size_t n = a1.size();
        if (n != a2.size()) return false;
        return consume(n) && a1 == a2;
    }

    bool data_value_eq(data_value const & a, data_value const & b) {
        if (a.raw() == b.raw()) return true;
        if (a.kind() != b.kind()) return false;
        switch (a.kind()) {
        case data_value_kind::String:
            return string_eq(a.get_string(), b.get_string());
        case data_value_kind::Syntax:
            // Syntax.structEq revisits shared nodes; bound it by both unfolded trees.
            return charge_payload(a.raw()) && charge_payload(b.raw()) && a == b;
        default:
            return a == b;
        }
    }

    bool mdata_eq(kvmap const & a, kvmap const & b) {
        object * it1 = a.raw();
        object * it2 = b.raw();
        while (!is_scalar(it1) && !is_scalar(it2)) {
            if (it1 == it2) return true;
            if (!consume()) return false;
            kvmap_entry const & e1 = head<kvmap_entry>(it1);
            kvmap_entry const & e2 = head<kvmap_entry>(it2);
            if (e1.fst() != e2.fst() || !data_value_eq(e1.snd(), e2.snd())) return false;
            it1 = cnstr_get(it1, 1);
            it2 = cnstr_get(it2, 1);
        }
        return is_scalar(it1) && is_scalar(it2);
    }

    bool literal_eq(literal const & a, literal const & b) {
        if (a.kind() != b.kind()) return false;
        switch (a.kind()) {
        case literal_kind::Nat:
            return a.get_nat() == b.get_nat();
        case literal_kind::String:
            return string_eq(a.get_string(), b.get_string());
        case literal_kind::ByteArray:
            return byte_array_eq(a.get_byte_array(), b.get_byte_array());
        }
        lean_unreachable(); // LCOV_EXCL_LINE
    }

    bool apply(expr const & a, expr const & b) {
        if (is_eqp(a, b))          return true;
        if (hash(a) != hash(b))    return false;
        return apply_core(a, b, false);
    }

    bool apply_core(expr const & a, expr const & b, bool root) {
        if (a.kind() != b.kind())  return false;
        switch (a.kind()) {
        case expr_kind::BVar: return bvar_idx(a) == bvar_idx(b);
        case expr_kind::Lit:  return literal_eq(lit_value(a), lit_value(b));
        case expr_kind::MVar: return mvar_name(a) == mvar_name(b);
        case expr_kind::FVar: return fvar_name(a) == fvar_name(b);
        case expr_kind::Sort: return sort_level(a) == sort_level(b);
        default: break;
        }
        if (!root && check_cache(a, b)) {
            return true;
        }
        if (!consume()) return false;
        switch (a.kind()) {
        case expr_kind::BVar:
        case expr_kind::Lit:
        case expr_kind::MVar:
        case expr_kind::FVar:
        case expr_kind::Sort:
            lean_unreachable(); // LCOV_EXCL_LINE
        case expr_kind::MData:
            return
                apply(mdata_expr(a), mdata_expr(b)) &&
                mdata_eq(mdata_data(a), mdata_data(b));
        case expr_kind::Proj:
            return
                apply(proj_expr(a), proj_expr(b)) &&
                proj_sname(a) == proj_sname(b) &&
                proj_idx(a) == proj_idx(b);
        case expr_kind::Const:
            return
                const_name(a) == const_name(b) &&
                compare(const_levels(a), const_levels(b), [](level const & l1, level const & l2) { return l1 == l2; });
        case expr_kind::App: {
            if (!apply(app_arg(a), app_arg(b))) return false;
            expr const * curr_a = &app_fn(a);
            expr const * curr_b = &app_fn(b);
            while (true) {
                if (is_eqp(*curr_a, *curr_b)) return true;
                if (!is_app(*curr_a)) break;
                if (!is_app(*curr_b)) return false;
                if (!consume()) return false;
                if (!apply(app_arg(*curr_a), app_arg(*curr_b))) return false;
                curr_a = &app_fn(*curr_a);
                curr_b = &app_fn(*curr_b);
            }
            return apply(*curr_a, *curr_b);
        }
        case expr_kind::Lambda: case expr_kind::Pi:
            return
                apply(binding_domain(a), binding_domain(b)) &&
                apply(binding_body(a), binding_body(b)) &&
                (!CompareBinderInfo || binding_name(a) == binding_name(b)) &&
                (!CompareBinderInfo || binding_info(a) == binding_info(b));
        case expr_kind::Let:
            return
                apply(let_type(a), let_type(b)) &&
                apply(let_value(a), let_value(b)) &&
                apply(let_body(a), let_body(b)) &&
                let_nondep(a) == let_nondep(b) &&
                (!CompareBinderInfo || let_name(a) == let_name(b));
        }
        lean_unreachable(); // LCOV_EXCL_LINE
    }

public:
    explicit budgeted_expr_eq_fn(size_t budget):m_initial_budget(budget), m_remaining(budget) {}
    ~budgeted_expr_eq_fn() {
        size_t consumed = m_initial_budget - m_remaining;
        if (consumed > 0) add_heartbeats(consumed);
    }
    // Keep the pair table out of the stack frame for trivial comparisons.
    __attribute__((noinline))
    static budgeted_eq_result compare_root(expr const & a, expr const & b, size_t budget) {
        budgeted_expr_eq_fn cmp(budget);
        if (cmp.apply_core(a, b, true)) return budgeted_eq_result::True;
        return cmp.m_exhausted ? budgeted_eq_result::Exhausted : budgeted_eq_result::False;
    }
};

budgeted_eq_result is_equal_budgeted(expr const & a, expr const & b, size_t budget) {
    if (is_eqp(a, b))          return budgeted_eq_result::True;
    if (hash(a) != hash(b))    return budgeted_eq_result::False;
    return budgeted_expr_eq_fn<false>::compare_root(a, b, budget);
}

extern "C" LEAN_EXPORT uint8 lean_expr_eqv_budgeted(b_obj_arg a_, b_obj_arg b_, size_t budget) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))          return static_cast<uint8>(budgeted_eq_result::True);
    if (hash(a) != hash(b))    return static_cast<uint8>(budgeted_eq_result::False);
    return static_cast<uint8>(budgeted_expr_eq_fn<false>::compare_root(a, b, budget));
}

extern "C" LEAN_EXPORT uint8 lean_expr_equal_budgeted(b_obj_arg a_, b_obj_arg b_, size_t budget) {
    expr const & a = TO_REF(expr, a_);
    expr const & b = TO_REF(expr, b_);
    if (is_eqp(a, b))          return static_cast<uint8>(budgeted_eq_result::True);
    if (hash(a) != hash(b))    return static_cast<uint8>(budgeted_eq_result::False);
    return static_cast<uint8>(budgeted_expr_eq_fn<true>::compare_root(a, b, budget));
}
}
