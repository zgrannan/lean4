/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <tuple>
#include <type_traits>
#include <functional>
#include <vector>
#include <cstring>
#include "runtime/interrupt.h"
#include "kernel/expr.h"
#include "kernel/expr_maps.h"
#include "util/alloc.h"

namespace lean {

struct replace_slot {
    lean_object * key;
    lean_object * val;
    uint32_t      offset;
    uint32_t      epoch;
};

static inline size_t replace_hash(lean_object * key, uint32_t offset) {
    uint64_t h = (static_cast<uint64_t>(reinterpret_cast<uintptr_t>(key)) >> 3)
               ^ (static_cast<uint64_t>(offset) * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    return static_cast<size_t>(h);
}

struct replace_cache {
    static constexpr size_t CAPACITY = 65536;
    static constexpr size_t MASK = CAPACITY - 1;
    static constexpr size_t MAX_LOAD = CAPACITY / 2;

    replace_slot                m_slots[CAPACITY];
    std::vector<lean_object *>  m_to_dec;
    uint32_t                    m_epoch = 0;
    bool                        m_in_use = false;

    replace_cache() = default;
    ~replace_cache() {
        for (lean_object * o : m_to_dec) {
            lean_dec_ref(o);
        }
        m_to_dec.clear();
    }

    uint32_t acquire() {
        if (LEAN_UNLIKELY(m_epoch > 0xFFFF0000u)) {
            std::memset(m_slots, 0, sizeof(m_slots));
            m_epoch = 0;
        }
        m_in_use = true;
        return ++m_epoch;
    }

    void release() {
        for (lean_object * o : m_to_dec) {
            lean_dec_ref(o);
        }
        m_to_dec.clear();
        m_in_use = false;
    }
};

replace_cache & get_thread_replace_cache();

class replace_cache_scope {
    replace_cache *            m_tls = nullptr;
    replace_slot *             m_slots = nullptr;
    size_t                     m_mask = 0;
    size_t                     m_count = 0;
    size_t                     m_max_load = 0;
    uint32_t                   m_epoch = 0;
    std::vector<replace_slot>  m_dyn;
    std::vector<lean_object *> m_local_to_dec;

    void grow(size_t new_cap) {
        std::vector<replace_slot> next(new_cap, replace_slot{nullptr, nullptr, 0, 0});
        size_t new_mask = new_cap - 1;
        if (m_slots) {
            size_t old_cap = m_mask + 1;
            uint32_t ep = m_epoch;
            for (size_t i = 0; i < old_cap; ++i) {
                replace_slot const & s = m_slots[i];
                if (s.epoch == ep) {
                    size_t idx = replace_hash(s.key, s.offset) & new_mask;
                    while (next[idx].epoch != 0) idx = (idx + 1) & new_mask;
                    next[idx] = {s.key, s.val, s.offset, 1};
                }
            }
            if (m_tls) {
                m_local_to_dec.swap(m_tls->m_to_dec);
                m_tls->m_in_use = false;
                m_tls = nullptr;
            }
        }
        m_dyn = std::move(next);
        m_slots = m_dyn.data();
        m_mask = new_mask;
        m_max_load = new_cap / 2;
        m_epoch = 1;
    }

    void init() {
        replace_cache & tls = get_thread_replace_cache();
        if (LEAN_LIKELY(!tls.m_in_use)) {
            m_epoch = tls.acquire();
            m_tls = &tls;
            m_slots = tls.m_slots;
            m_mask = replace_cache::MASK;
            m_max_load = replace_cache::MAX_LOAD;
        } else {
            grow(256);
        }
    }

public:
    replace_cache_scope() = default;
    ~replace_cache_scope() {
        if (m_tls) {
            m_tls->release();
        } else if (!m_local_to_dec.empty()) {
            for (lean_object * o : m_local_to_dec) {
                lean_dec_ref(o);
            }
        }
    }

    lean_object * find(lean_object * key, uint32_t offset) const {
        if (!m_slots) return nullptr;
        size_t idx = replace_hash(key, offset) & m_mask;
        uint32_t ep = m_epoch;
        while (true) {
            replace_slot const & s = m_slots[idx];
            if (s.epoch != ep) return nullptr;
            if (s.key == key && s.offset == offset) return s.val;
            idx = (idx + 1) & m_mask;
        }
    }

    void insert(lean_object * key, uint32_t offset, lean_object * val) {
        if (LEAN_UNLIKELY(!m_slots)) init();
        if (LEAN_UNLIKELY(m_count >= m_max_load)) {
            grow((m_mask + 1) * 2);
        }
        if (!lean_is_scalar(val) && lean_has_rc(val)) {
            lean_inc_ref(val);
            if (m_tls) {
                m_tls->m_to_dec.push_back(val);
            } else {
                m_local_to_dec.push_back(val);
            }
        }
        size_t idx = replace_hash(key, offset) & m_mask;
        uint32_t ep = m_epoch;
        while (true) {
            replace_slot & s = m_slots[idx];
            if (s.epoch != ep) {
                s.key    = key;
                s.val    = val;
                s.offset = offset;
                s.epoch  = ep;
                ++m_count;
                return;
            }
            if (s.key == key && s.offset == offset) {
                s.val = val;
                return;
            }
            idx = (idx + 1) & m_mask;
        }
    }
};

template<typename Policy>
class replace_custom_fn {
    replace_cache_scope m_cache;
    Policy const &      m_policy;
    bool                m_use_cache;

    expr save_result(expr const & e, unsigned offset, expr r, bool shared) {
        if (shared) {
            m_cache.insert(e.raw(), offset, r.raw());
        }
        return r;
    }

    expr apply(expr const & e, unsigned offset) {
        if (m_policy.should_return_self(e, offset)) {
            return e;
        }
        if (Policy::only_atomic && is_atomic(e)) {
            return m_policy.visit_atomic(e, offset);
        }
        bool shared = false;
        if (m_use_cache && !is_likely_unshared(e)) {
            if (lean_object * cached = m_cache.find(e.raw(), offset)) {
                return expr(cached, true);
            }
            shared = true;
        }
        if (!Policy::only_atomic) {
            if (optional<expr> r = m_policy.visit(e, offset)) {
                return save_result(e, offset, std::move(*r), shared);
            }
        }
        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::Sort:
        case expr_kind::BVar:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            return e;
        case expr_kind::MData: {
            expr new_e = apply(mdata_expr(e), offset);
            return save_result(e, offset, update_mdata(e, new_e), shared);
        }
        case expr_kind::Proj: {
            expr new_e = apply(proj_expr(e), offset);
            return save_result(e, offset, update_proj(e, new_e), shared);
        }
        case expr_kind::App: {
            expr new_f = apply(app_fn(e), offset);
            expr new_a = apply(app_arg(e), offset);
            return save_result(e, offset, update_app(e, new_f, new_a), shared);
        }
        case expr_kind::Pi: case expr_kind::Lambda: {
            expr new_d = apply(binding_domain(e), offset);
            expr new_b = apply(binding_body(e), offset+1);
            return save_result(e, offset, update_binding(e, new_d, new_b), shared);
        }
        case expr_kind::Let: {
            expr new_t = apply(let_type(e), offset);
            expr new_v = apply(let_value(e), offset);
            expr new_b = apply(let_body(e), offset+1);
            return save_result(e, offset, update_let(e, new_t, new_v, new_b), shared);
        }
        }
        lean_unreachable();
    }
public:
    replace_custom_fn(Policy const & policy, bool use_cache = true):
        m_policy(policy),
        m_use_cache(use_cache) {}
    expr operator()(expr const & e) { return apply(e, 0); }
};

template<typename Policy>
inline expr replace_custom(expr const & e, Policy const & policy, bool use_cache = true) {
    return replace_custom_fn<Policy>(policy, use_cache)(e);
}

/**
   \brief Apply <tt>f</tt> to the subexpressions of a given expression.

   f is invoked for each subexpression \c s of the input expression e.
   In a call <tt>f(s, n)</tt>, n is the scope level, i.e., the number of
   bindings operators that enclosing \c s. The replaces only visits children of \c e
   if f return none_expr.
*/
expr replace(expr const & e, std::function<optional<expr>(expr const &, unsigned)> const & f, bool use_cache = true);
inline expr replace(expr const & e, std::function<optional<expr>(expr const &)> const & f, bool use_cache = true) {
    return replace(e, [&](expr const & e, unsigned) { return f(e); }, use_cache);
}

template<typename F>
struct functor_replace_policy {
    static constexpr bool only_atomic = false;
    F const & m_f;
    bool should_return_self(expr const &, unsigned) const { return false; }
    expr visit_atomic(expr const & e, unsigned) const { return e; }
    optional<expr> visit(expr const & e, unsigned offset) const {
        return m_f(e, offset);
    }
};

template<typename F>
requires std::is_invocable_r_v<optional<expr>, F const &, expr const &, unsigned> &&
         (!std::is_same_v<std::remove_cvref_t<F>, std::function<optional<expr>(expr const &, unsigned)>>)
inline expr replace(expr const & e, F const & f, bool use_cache = true) {
    return replace_custom(e, functor_replace_policy<F>{f}, use_cache);
}
}
