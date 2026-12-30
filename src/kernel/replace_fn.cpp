/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include "kernel/replace_fn.h"

namespace lean {
expr replace(expr const & e, std::function<optional<expr>(expr const &, unsigned)> const & f, bool use_cache) {
    return replace_tpl(e, f, use_cache);
}

extern "C" LEAN_EXPORT obj_res lean_replace_expr(b_obj_arg f, b_obj_arg e) {
    return replace_unscoped(TO_REF(expr, e), [=](expr const & m) -> optional<expr> {
        lean_inc_ref(m.raw());
        lean_inc_ref(f);
        lean_object * r = lean_apply_1(f, m.raw());
        if (lean_is_scalar(r))
            return none_expr();
        expr result = retain_expr(lean_ctor_get(r, 0));
        lean_dec_ref(r);
        return some_expr(std::move(result));
    }).steal();
}
}
