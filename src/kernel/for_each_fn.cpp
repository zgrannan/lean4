/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <vector>
#include <cstring>
#include <memory>
#include <unordered_map>
#include <utility>
#include "runtime/memory.h"
#include "runtime/interrupt.h"
#include "runtime/flet.h"
#include "util/name_set.h"
#include "kernel/for_each_fn.h"
#include "kernel/ptr_pair_set.h"

namespace lean {

struct for_each_slot {
    lean_object * key;
    uint32_t      offset;
    uint32_t      epoch;
};

static inline size_t for_each_hash(lean_object * key, uint32_t offset) {
    uint64_t h = (static_cast<uint64_t>(reinterpret_cast<uintptr_t>(key)) >> 3)
               ^ (static_cast<uint64_t>(offset) * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdULL;
    h ^= h >> 33;
    return static_cast<size_t>(h);
}

struct for_each_tls_cache {
    static constexpr size_t CAPACITY = 16384;
    static constexpr size_t MASK = CAPACITY - 1;
    static constexpr size_t MAX_LOAD = CAPACITY / 2;

    for_each_slot m_slots[CAPACITY];
    uint32_t      m_epoch = 0;
    bool          m_in_use = false;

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

static thread_local for_each_tls_cache g_for_each_cache;

class for_each_visited {
    for_each_slot *            m_slots = nullptr;
    size_t                     m_mask = 0;
    size_t                     m_count = 0;
    size_t                     m_max_load = 0;
    uint32_t                   m_epoch = 0;
    bool                       m_owns_tls = false;
    std::vector<for_each_slot> m_dyn;

    void grow(size_t new_cap) {
        std::vector<for_each_slot> next(new_cap, for_each_slot{nullptr, 0, 0});
        size_t new_mask = new_cap - 1;
        if (m_slots) {
            size_t old_cap = m_mask + 1;
            uint32_t ep = m_epoch;
            for (size_t i = 0; i < old_cap; ++i) {
                for_each_slot const & s = m_slots[i];
                if (s.epoch == ep) {
                    size_t idx = for_each_hash(s.key, s.offset) & new_mask;
                    while (next[idx].epoch != 0) idx = (idx + 1) & new_mask;
                    next[idx] = {s.key, s.offset, 1};
                }
            }
            if (m_owns_tls) {
                g_for_each_cache.release();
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
        if (LEAN_LIKELY(!g_for_each_cache.m_in_use)) {
            m_epoch = g_for_each_cache.acquire();
            m_slots = g_for_each_cache.m_slots;
            m_mask = for_each_tls_cache::MASK;
            m_max_load = for_each_tls_cache::MAX_LOAD;
            m_owns_tls = true;
        } else {
            grow(256);
        }
    }

public:
    ~for_each_visited() {
        if (m_owns_tls) g_for_each_cache.release();
    }

    bool check_and_insert(lean_object * key, uint32_t offset) {
        if (LEAN_UNLIKELY(!m_slots)) init();
        size_t idx = for_each_hash(key, offset) & m_mask;
        uint32_t ep = m_epoch;
        while (true) {
            for_each_slot & s = m_slots[idx];
            if (s.epoch != ep) {
                if (LEAN_UNLIKELY(m_count >= m_max_load)) {
                    grow((m_mask + 1) * 2);
                    return check_and_insert(key, offset);
                }
                s.key = key;
                s.offset = offset;
                s.epoch = ep;
                ++m_count;
                return false;
            }
            if (s.key == key && s.offset == offset)
                return true;
            idx = (idx + 1) & m_mask;
        }
    }
};

/*
If `partial_apps = true`, then given a term `g a b`, we also apply the function `m_f` to `g a`,
and not only to `g`, `a`, and `b`.
*/
template<bool partial_apps, typename F> class for_each_fn {
    for_each_visited m_visited;
    bool             m_default_done = false;
    bool &           m_done;
    F                m_f;

    bool visited(expr const & e) {
        if (is_likely_unshared(e)) return false;
        return m_visited.check_and_insert(e.raw(), 0);
    }

    void apply_fn(expr const & e) {
        if (LEAN_UNLIKELY(m_done)) return;
        if (is_app(e)) {
            apply_fn(app_fn(e));
            if (LEAN_UNLIKELY(m_done)) return;
            apply(app_arg(e));
        } else {
            apply(e);
        }
    }

    void apply(expr const & e) {
        if (LEAN_UNLIKELY(m_done)) return;
        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::BVar: case expr_kind::Sort:
            m_f(e);
            return;
        default:
            break;
        }

        if (visited(e))
            return;

        if (!m_f(e))
            return;

        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::BVar:
        case expr_kind::Sort:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            return;
        case expr_kind::MData:
            apply(mdata_expr(e));
            return;
        case expr_kind::Proj:
            apply(proj_expr(e));
            return;
        case expr_kind::App:
            if (partial_apps)
                apply(app_fn(e));
            else
                apply_fn(app_fn(e));
            if (LEAN_UNLIKELY(m_done)) return;
            apply(app_arg(e));
            return;
        case expr_kind::Lambda: case expr_kind::Pi:
            apply(binding_domain(e));
            if (LEAN_UNLIKELY(m_done)) return;
            apply(binding_body(e));
            return;
        case expr_kind::Let:
            apply(let_type(e));
            if (LEAN_UNLIKELY(m_done)) return;
            apply(let_value(e));
            if (LEAN_UNLIKELY(m_done)) return;
            apply(let_body(e));
            return;
        }
    }

public:
    for_each_fn(F && f):m_done(m_default_done), m_f(std::forward<F>(f)) {}
    for_each_fn(F && f, bool & done):m_done(done), m_f(std::forward<F>(f)) {}
    void operator()(expr const & e) { apply(e); }
};

template<typename F> class for_each_offset_fn {
    for_each_visited m_visited;
    F                m_f;

    bool visited(expr const & e, unsigned offset) {
        if (is_likely_unshared(e)) return false;
        return m_visited.check_and_insert(e.raw(), offset);
    }

    void apply(expr const & e, unsigned offset) {
        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::BVar: case expr_kind::Sort:
            m_f(e, offset);
            return;
        default:
            break;
        }

        if (visited(e, offset))
            return;

        if (!m_f(e, offset))
            return;

        switch (e.kind()) {
        case expr_kind::Const: case expr_kind::BVar:
        case expr_kind::Sort:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            return;
        case expr_kind::MData:
            apply(mdata_expr(e), offset);
            return;
        case expr_kind::Proj:
            apply(proj_expr(e), offset);
            return;
        case expr_kind::App:
            apply(app_fn(e), offset);
            apply(app_arg(e), offset);
            return;
        case expr_kind::Lambda: case expr_kind::Pi:
            apply(binding_domain(e), offset);
            apply(binding_body(e), offset+1);
            return;
        case expr_kind::Let:
            apply(let_type(e), offset);
            apply(let_value(e), offset);
            apply(let_body(e), offset+1);
            return;
        }
    }

public:
    for_each_offset_fn(F && f):m_f(std::forward<F>(f)) {}
    void operator()(expr const & e) { apply(e, 0); }
};

void for_each(expr const & e, std::function<bool(expr const &)> && f) { // NOLINT
    return for_each_fn<true, std::function<bool(expr const &)> &>(f)(e);
}

void for_each(expr const & e, std::function<bool(expr const &, unsigned)> && f) { // NOLINT
    return for_each_offset_fn<std::function<bool(expr const &, unsigned)> &>(f)(e);
}

extern "C" LEAN_EXPORT obj_res lean_find_expr(b_obj_arg p, b_obj_arg e_) {
    lean_object * found = nullptr;
    bool done = false;
    expr const & e = TO_REF(expr, e_);
    auto cb = [&](expr const & e) -> bool {
        if (done) return false;
        lean_inc(p);
        lean_inc_ref(e.raw());
        if (lean_unbox(lean_apply_1(p, e.raw()))) {
            found = e.raw();
            done = true;
            return false;
        }
        return true;
    };
    for_each_fn<true, decltype(cb) &>(cb, done)(e);
    if (found) {
        lean_inc_ref(found);
        lean_object * r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, found);
        return r;
    } else {
        return lean_box(0);
    }
}

/*
Similar to `lean_find_expr`, but `p` returns
```
inductive FindStep where
  /-- Found desired subterm -/ | found
  /-- Search subterms -/ | visit
  /-- Do not search subterms -/ | done
```
*/
extern "C" LEAN_EXPORT obj_res lean_find_ext_expr(b_obj_arg p, b_obj_arg e_) {
    lean_object * found = nullptr;
    bool done = false;
    expr const & e = TO_REF(expr, e_);
    // Recall that `findExt?` skips partial applications.
    auto cb = [&](expr const & e) -> bool {
        if (done) return false;
        lean_inc(p);
        lean_inc_ref(e.raw());
        switch(lean_unbox(lean_apply_1(p, e.raw()))) {
        case 0: // found
            found = e.raw();
            done = true;
            return false;
        case 1: // visit
            return true;
        case 2: // done
            return false;
        default:
            lean_unreachable();
        }
    };
    for_each_fn<false, decltype(cb) &>(cb, done)(e);
    if (found) {
        lean_inc_ref(found);
        lean_object * r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, found);
        return r;
    } else {
        return lean_box(0);
    }
}

static name const & get_sorry_ax_name() {
    static name const * g_sorry_ax = []() {
        name * n = new name("sorryAx");
        mark_persistent(n->raw());
        return n;
    }();
    return *g_sorry_ax;
}

extern "C" LEAN_EXPORT uint8 lean_expr_has_sorry(b_obj_arg e_) {
    expr const & root = TO_REF(expr, e_);
    name const & sorry_name = get_sorry_ax_name();
    bool found = false;
    auto cb = [&](expr const & e) -> bool {
        if (is_constant(e)) {
            if (const_name(e) == sorry_name) {
                found = true;
            }
            return false;
        }
        return true;
    };
    for_each_fn<false, decltype(cb) &>(cb, found)(root);
    return found ? 1 : 0;
}

struct fold_consts_cache {
    static constexpr size_t NAME_CAP = 4096;
    static constexpr size_t NAME_MASK = NAME_CAP - 1;
    static constexpr size_t NAME_MAX_LOAD = 3072;

    struct name_slot {
        lean_object * name;
        uint64_t      hash;
        uint32_t      epoch;
    };

    name_slot m_name_slots[NAME_CAP];
    name_set  m_overflow_names;
    uint32_t  m_epoch = 0;
    uint32_t  m_name_count = 0;
    bool      m_has_overflow = false;
    bool      m_in_use = false;

    void enter() {
        if (LEAN_UNLIKELY(m_epoch > 0xFFFF0000u)) {
            std::memset(m_name_slots, 0, sizeof(m_name_slots));
            m_epoch = 0;
        }
        ++m_epoch;
        m_name_count = 0;
        m_has_overflow = false;
        m_in_use = true;
    }

    void leave() {
        if (LEAN_UNLIKELY(m_has_overflow)) {
            m_overflow_names = name_set();
            m_has_overflow = false;
        }
        m_in_use = false;
    }

    bool mark_const_visited(lean_object * c) {
        uint64_t h = lean_name_hash(c);
        size_t idx = static_cast<size_t>(h) & NAME_MASK;
        uint32_t ep = m_epoch;
        for (unsigned probes = 0; probes < 64; ++probes) {
            name_slot & s = m_name_slots[idx];
            if (s.epoch != ep) {
                if (LEAN_UNLIKELY(m_has_overflow)) {
                    name n(c, true);
                    if (m_overflow_names.contains(n))
                        return false;
                }
                if (LEAN_LIKELY(m_name_count < NAME_MAX_LOAD)) {
                    s.name  = c;
                    s.hash  = h;
                    s.epoch = ep;
                    ++m_name_count;
                    return true;
                }
                break;
            }
            if (s.name == c || (s.hash == h && lean_name_eq(s.name, c))) {
                return false;
            }
            idx = (idx + 1) & NAME_MASK;
        }
        name n(c, true);
        if (m_has_overflow && m_overflow_names.contains(n)) {
            return false;
        }
        m_has_overflow = true;
        m_overflow_names.insert(n);
        return true;
    }
};

static thread_local fold_consts_cache g_fold_consts_cache;

class fold_consts_fn {
    fold_consts_cache *                m_cache;
    std::unique_ptr<fold_consts_cache> m_owned_cache;
    for_each_visited                   m_visited;
    lean_object *                      m_acc;
    lean_object *                      m_f;

    void visit_const(lean_object * c) {
        if (m_cache->mark_const_visited(c)) {
            lean_inc(m_f);
            lean_inc(c);
            m_acc = lean_apply_2(m_f, c, m_acc);
        }
    }

    void visit(expr const & e) {
        switch (e.kind()) {
        case expr_kind::BVar:
        case expr_kind::FVar:
        case expr_kind::MVar:
        case expr_kind::Sort:
        case expr_kind::Lit:
            return;
        case expr_kind::Const:
            visit_const(const_name(e).raw());
            return;
        default:
            break;
        }
        if (!is_likely_unshared(e) && m_visited.check_and_insert(e.raw(), 0))
            return;
        switch (e.kind()) {
        case expr_kind::MData:
            visit(mdata_expr(e));
            return;
        case expr_kind::Proj:
            visit_const(proj_sname(e).raw());
            visit(proj_expr(e));
            return;
        case expr_kind::App:
            visit(app_fn(e));
            visit(app_arg(e));
            return;
        case expr_kind::Lambda:
        case expr_kind::Pi:
            visit(binding_domain(e));
            visit(binding_body(e));
            return;
        case expr_kind::Let:
            visit(let_type(e));
            visit(let_value(e));
            visit(let_body(e));
            return;
        default:
            return;
        }
    }

public:
    fold_consts_fn(lean_object * init, lean_object * f) : m_acc(init), m_f(f) {
        if (LEAN_LIKELY(!g_fold_consts_cache.m_in_use)) {
            m_cache = &g_fold_consts_cache;
        } else {
            m_owned_cache = std::make_unique<fold_consts_cache>();
            std::memset(m_owned_cache->m_name_slots, 0, sizeof(m_owned_cache->m_name_slots));
            m_cache = m_owned_cache.get();
        }
        m_cache->enter();
    }

    ~fold_consts_fn() {
        m_cache->leave();
    }

    lean_object * operator()(expr const & e) {
        visit(e);
        return m_acc;
    }
};

extern "C" LEAN_EXPORT obj_res lean_expr_fold_consts(obj_arg e_obj, obj_arg init, obj_arg f) {
    lean_object * res = fold_consts_fn(init, f)(TO_REF(expr, e_obj));
    lean_dec(e_obj);
    lean_dec(f);
    return res;
}
}
