/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Julia Himmel
*/

/*
Compiles all of mimalloc (`static.c`) together with the runtime's small-object allocation entry
point in a single translation unit so that mimalloc's allocation fast path inlines into it:
compiled Lean code reaches the allocator, including the heartbeat update, with a single call.
`static.c` must come first so that mimalloc's headers configure themselves from this variant's
`MI_*` flags (see `add_mimalloc_variant` in `CMakeLists.txt`) before `lean/mimalloc.h` is seen.
*/
#include <static.c>

// mimalloc's `atomic.h` already defined `_Atomic` for C++; `lean.h` redefines it identically
#undef _Atomic

#include <cstring>
#include <lean/lean.h>
#include "runtime/alloc.h"
#include "runtime/debug.h"

/* The initial cache value is mimalloc's read-only empty theap — the same sentinel mimalloc uses
   for its own default-theap thread-local: its free-page lookup always misses, routing allocations
   into the generic path, which handles an uninitialized theap. This keeps the fast path free of
   an initialization check while threads that skip `lean_mi_theap_cache_init` stay correct. The
   sentinel is internal to mimalloc but part of this translation unit. */
#ifdef _MSC_VER
extern "C" __declspec(thread) lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty };
#else
extern "C" __thread lean_runtime_tls lean_g_tls = { 0, (mi_theap_t*)&_mi_theap_empty };
#endif

extern "C" void lean_mi_theap_cache_init(void) {
    lean_g_tls.mi_theap_default = mi_theap_get_default();
}

static inline mi_theap_t * prepare_small_alloc(size_t sz) {
    lean_runtime_tls * tls = &lean_g_tls;
    tls->heartbeat++;
    lean_assert(sz > 0 && sz % LEAN_OBJECT_SIZE_DELTA == 0 && sz <= MI_SMALL_SIZE_MAX);
    LEAN_ASSUME(sz % LEAN_OBJECT_SIZE_DELTA == 0);
    /* Feeding the cached theap into mimalloc saves the load of mimalloc's own thread-local: the
       heartbeat update and the theap read share one TLS address computation. */
    return tls->mi_theap_default;
}

static inline size_t small_alloc_words(size_t sz) {
    static_assert(LEAN_OBJECT_SIZE_DELTA % sizeof(size_t) == 0);
    return sz / sizeof(size_t);
}

static inline lean_object * alloc_small(mi_theap_t * theap, size_t sz) {
    void * mem = mi_theap_wmalloc_small(theap, small_alloc_words(sz));
    if (LEAN_UNLIKELY(mem == NULL)) lean_internal_panic_out_of_memory();
    return (lean_object *)mem;
}

extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_object_core(unsigned sz) {
    lean_object * o = alloc_small(prepare_small_alloc(sz), sz);
    /* `m_cs_sz` must be the exact (aligned) requested size, not mimalloc's potentially larger
       block size: `lean_small_object_size` and `leangz` rely on it. */
    o->m_cs_sz = sz;
    return o;
}

static inline lean_object * init_small_ctor(lean_object * o, lean_ctor_header header) {
    // Copy the packed argument intact to avoid extracting and storing its fields separately.
    constexpr size_t offset = offsetof(lean_object, m_cs_sz);
    static_assert(offset + sizeof(lean_ctor_header) == sizeof(lean_object));
    static_assert(offset + offsetof(lean_ctor_header, num_objs) == offsetof(lean_object, m_other));
    static_assert(offset + offsetof(lean_ctor_header, tag) == offsetof(lean_object, m_tag));
    lean_internal_set_rc(o, 1);
    std::memcpy(reinterpret_cast<unsigned char *>(o) + offset, &header, sizeof(header));
    return o;
}

static mi_decl_noinline lean_object * alloc_small_ctor_slow(lean_ctor_header header, mi_theap_t * theap) {
    return init_small_ctor(alloc_small(theap, header.size), header);
}

extern "C" LEAN_EXPORT LEAN_ATTR_MALLOC lean_object * lean_alloc_small_ctor(lean_ctor_header header) {
    size_t sz = header.size;
    mi_theap_t * theap = prepare_small_alloc(sz);
    // Mirroring mi_theap_wmalloc_small's page lookup lets Clang tail-call the refill path
    // without saving the header on every allocation. Both paths use the same allocator.
    auto * page = mi_theap_get_free_small_page(theap, small_alloc_words(sz) + MI_PADDING_WSIZE, true);
    if (LEAN_UNLIKELY(page->free == nullptr)) return alloc_small_ctor_slow(header, theap);
    lean_object * o = alloc_small(theap, sz);
#if MI_SAMPLE != 2
    // Fine-grained sampling can divert the allocation to a different page.
    lean_assert(mi_ptr_page(o) == page);
    mi_prefetch_write(page->free);
#endif
    return init_small_ctor(o, header);
}
