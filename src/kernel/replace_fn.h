/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <functional>
#include <limits>
#include <memory>
#include <utility>
#include "runtime/interrupt.h"
#include "kernel/expr.h"
#include "kernel/expr_maps.h"
#include "util/alloc.h"

namespace lean {
/* The cache of `replace_rec_fn` and similar traversals maps a subterm (by address) and an offset
   to its result. The first entries are stored in a flat array, then moved to an open-addressed
   table. Keys are borrowed from the traversed term. */
template<bool own_values>
class replace_cache_core {
    struct slot {
        lean_object * m_key;
        unsigned      m_offset;
        uint32_t      m_epoch;
        lean_object * m_val;
    };
    struct storage {
        std::unique_ptr<slot[]> entries;
        size_t mask;
        uint32_t epoch;
    };
    // A traversal takes exclusive ownership of the table. A nested traversal gets a separate table.
    static inline thread_local storage s_spare{};
    static constexpr size_t max_retained_capacity = 65536;
    // Small traversals need neither hashing nor a zero-initialized table.
    static constexpr size_t initial_capacity = 8;
    slot m_initial[initial_capacity];
    std::unique_ptr<slot[]> m_slots;
    size_t m_mask  = 0;
    size_t m_size  = 0;
    uint32_t m_epoch = 1;

    static size_t hash_of(lean_object * k, unsigned offset) {
        uint64_t h = (reinterpret_cast<uint64_t>(k) >> 3) ^ (static_cast<uint64_t>(offset) * 0x9E3779B97F4A7C15ull);
        h *= 0xBF58476D1CE4E5B9ull;
        return static_cast<size_t>(h ^ (h >> 31));
    }
    void place(lean_object * k, unsigned offset, lean_object * v) {
        size_t i = hash_of(k, offset) & m_mask;
        while (m_slots[i].m_epoch == m_epoch)
            i = (i + 1) & m_mask;
        m_slots[i] = slot{k, offset, m_epoch, v};
    }
    void grow() {
        if constexpr (!own_values) {
            if (!m_slots && s_spare.entries) {
                m_slots = std::move(s_spare.entries);
                m_mask = s_spare.mask;
                m_epoch = s_spare.epoch + 1;
                for (auto const & s : m_initial)
                    place(s.m_key, s.m_offset, s.m_val);
                return;
            }
        }
        size_t old_cap = m_slots ? m_mask + 1 : initial_capacity;
        // Start hashing with room for 64 entries. Grow small tables fourfold to
        // avoid repeated rehashing, then double to bound the space overhead.
        size_t cap = !m_slots ? 128 : (m_size < 4096 ? 8 : 4) * m_size;
        auto old = std::exchange(m_slots, std::make_unique<slot[]>(cap));
        m_mask = cap - 1;
        slot * entries = old ? old.get() : m_initial;
        for (size_t i = 0; i < old_cap; i++)
            if (entries[i].m_epoch == m_epoch)
                place(entries[i].m_key, entries[i].m_offset, entries[i].m_val);
    }
    lean_object * find_initial(lean_object * k, unsigned offset) const {
        for (size_t i = 0; i < m_size; i++)
            if (m_initial[i].m_key == k && m_initial[i].m_offset == offset)
                return m_initial[i].m_val;
        return nullptr;
    }
public:
    replace_cache_core() {}
    replace_cache_core(replace_cache_core const &) = delete;
    ~replace_cache_core() {
        if constexpr (own_values) {
            slot * entries = m_slots ? m_slots.get() : m_initial;
            size_t count = m_slots ? m_mask + 1 : m_size;
            for (size_t i = 0; i < count; i++)
                if (entries[i].m_epoch == m_epoch)
                    lean_dec(entries[i].m_val);
        } else if (m_slots && m_mask < max_retained_capacity &&
                   m_epoch != std::numeric_limits<uint32_t>::max() &&
                   (!s_spare.entries || m_mask > s_spare.mask)) {
            s_spare = {std::move(m_slots), m_mask, m_epoch};
        }
    }
    /* The cached result for `k` at `offset`, or `nullptr`; borrowed. */
    lean_object * find(lean_object * k, unsigned offset = 0) const {
        if (!m_slots)
            return find_initial(k, offset);
        size_t i = hash_of(k, offset) & m_mask;
        while (m_slots[i].m_epoch == m_epoch) {
            if (m_slots[i].m_key == k && m_slots[i].m_offset == offset)
                return m_slots[i].m_val;
            i = (i + 1) & m_mask;
        }
        return nullptr;
    }
    void insert_new(lean_object * k, unsigned offset, object_ref const & v) {
        lean_assert(!find(k, offset));
        if (!m_slots && m_size < initial_capacity) {
            m_initial[m_size] = slot{k, offset, m_epoch, v.raw()};
        } else {
            if (!m_slots || 2 * (m_size + 1) > m_mask + 1)
                grow();
            place(k, offset, v.raw());
        }
        if constexpr (own_values) lean_inc(v.raw());
        m_size++;
    }
};

using replace_cache = replace_cache_core<true>;

// The input keeps unchanged subterms alive. A changed child lives in a local variable
// until its new parent takes ownership. Traversals that discard children (e.g. beta
// reduction after instantiating metavariables) must use the owning cache.
using borrowed_replace_cache = replace_cache_core<false>;

// The `expr(r, true)` constructor internally calls the generic `inc(r)`.
// A live `Expr` is always a heap object, so we can skip the scalar check.
inline expr retain_expr(b_obj_arg e) {
    lean_inc_ref(e);
    return expr(e);
}

/* The default `skip` of `replace_tpl`: no subterm is skipped. */
struct replace_skip_none {
    bool operator()(expr const &, unsigned) const { return false; }
};

/** \brief Top-down expression replacement with an optional cache for shared subterms.

    Both callbacks receive a subterm `e` and the number of binders `offset` crossed
    since the root. The same subterm can have different replacements at different
    depths, so the cache key includes both the address of `e` and `offset`.

    `F` is the type of the replacement function. If `f(e, offset)` returns
    `some_expr(r)`, use `r` without visiting the children of `e`. If it returns
    `none_expr()`, recursively replace the children and update `e`.

    `S` is the type of the optional shortcut `skip`. It runs before the cache lookup
    and before `f`. A Boolean shortcut can return `true` to reuse `e`. A pointer
    shortcut can return a borrowed `expr const *` to an existing result, for example
    an entry in a substitution array. The pointer must remain valid until the caller
    copies the `expr` handle. Either shortcut must agree with the full traversal.
    Returning `false` or `nullptr` continues with the usual lookup and visit. */
template<typename F, typename S, bool track_binders = true>
class replace_rec_fn {
    static constexpr unsigned binder_step = track_binders ? 1 : 0;
    borrowed_replace_cache m_cache;
    F const & m_f;
    S         m_skip;
    bool      m_use_cache;

    static expr const * reuse(expr const & e, bool skip) { return skip ? &e : nullptr; }
    static expr const * reuse(expr const &, expr const * r) { return r; }

    // A recursive call returns nullptr for an unchanged node or one owned reference.
    static lean_obj_res retain_if_changed(expr const & e, b_obj_arg r) {
        if (e.raw() == r) return nullptr;
        lean_inc_ref(r);
        return r;
    }

    static expr materialize(optional<expr> & change, expr const & original) {
        return change ? std::move(*change) : retain_expr(original.raw());
    }

    LEAN_ALWAYS_INLINE optional<expr> apply(expr const & e, unsigned offset) {
        expr const * shortcut = reuse(e, m_skip(e, offset));
        lean_obj_res r = shortcut ? retain_if_changed(e, shortcut->raw()) : apply_core(e, offset);
        return r ? some_expr(expr(r)) : none_expr();
    }

    lean_obj_res apply_core(expr const & e, unsigned offset) {
        bool shared = false;
        if (m_use_cache && (track_binders ? !is_likely_unshared(e) : is_shared(e))) {
            if (lean_object * r = m_cache.find(e.raw(), offset))
                return retain_if_changed(e, r);
            shared = true;
        }
        return visit(e, offset, shared);
    }

    LEAN_ALWAYS_INLINE optional<expr> visit_children(expr const & e, unsigned offset) {
        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::Sort:
        case expr_kind::BVar:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            return none_expr();
        case expr_kind::MData:
            if (auto child = apply(mdata_expr(e), offset))
                return update_mdata(e, std::move(*child));
            return none_expr();
        case expr_kind::Proj:
            if (auto child = apply(proj_expr(e), offset))
                return update_proj(e, std::move(*child));
            return none_expr();
        case expr_kind::App: {
            auto fn = apply(app_fn(e), offset);
            auto arg = apply(app_arg(e), offset);
            if (!fn && !arg) return none_expr();
            return update_app(e, materialize(fn, app_fn(e)), materialize(arg, app_arg(e)));
        }
        case expr_kind::Pi: case expr_kind::Lambda: {
            auto domain = apply(binding_domain(e), offset);
            auto body = apply(binding_body(e), offset + binder_step);
            if (!domain && !body) return none_expr();
            return update_binding(e, materialize(domain, binding_domain(e)), materialize(body, binding_body(e)));
        }
        case expr_kind::Let: {
            auto type = apply(let_type(e), offset);
            auto value = apply(let_value(e), offset);
            auto body = apply(let_body(e), offset + binder_step);
            if (!type && !value && !body) return none_expr();
            return update_let(e, materialize(type, let_type(e)), materialize(value, let_value(e)),
                              materialize(body, let_body(e)));
        }
        }
        lean_unreachable();
    }

    lean_obj_res visit(expr const & e, unsigned offset, bool shared) {
        optional<expr> r = m_f(e, offset);
        if (!r) r = visit_children(e, offset);
        // The cache missed before visiting the children. Only strict subterms could
        // have been inserted since then, and unchanged shared nodes need an entry too.
        if (shared)
            m_cache.insert_new(e.raw(), offset, r ? *r : e);
        return r && !is_eqp(*r, e) ? r->steal() : nullptr;
    }
public:
    replace_rec_fn(F const & f, S const & skip, bool use_cache):m_f(f), m_skip(skip), m_use_cache(use_cache) {}

    /* `&&` guards against reusing a named visitor for a second root. Once the first
       input or result is released, the cache may contain dangling pointers. */
    expr operator()(expr const & e) && {
        // The root can only occur once in its own traversal.
        if (expr const * r = reuse(e, m_skip(e, 0)))
            return retain_expr(r->raw());
        if (lean_obj_res r = visit(e, 0, false))
            return expr(r);
        return retain_expr(e.raw());
    }
};

/** \brief `replace` for a statically known `f`, avoiding the `std::function` indirection at every visited node.
    See `replace_rec_fn` for the contracts of `f` and `skip`. */
template<typename F, typename S = replace_skip_none>
expr replace_tpl(expr const & e, F const & f, bool use_cache = true, S const & skip = S()) {
    return replace_rec_fn<F, S>(f, skip, use_cache)(e);
}

// An offset-independent substitution can reuse the same result at different binder depths.
template<typename F, typename S = replace_skip_none>
expr replace_unscoped(expr const & e, F const & f, S const & skip = S()) {
    auto visit = [&](expr const & m, unsigned) { return f(m); };
    return replace_rec_fn<decltype(visit), S, false>(visit, skip, true)(e);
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
}
