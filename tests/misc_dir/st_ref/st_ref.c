#include <lean/lean.h>

int printf(char const *fmt, ...);
int strcmp(char const *, char const *);
void lean_initialize_runtime_module(void);

#define CHECK(c) do { if (!(c)) { printf("failed at line %d: %s\n", __LINE__, #c); return 1; } } while (0)

static int check_ownership(void) {
    lean_object *field = lean_alloc_ctor(0, 0, 0);
    lean_object *value = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(value, 0, field);
    lean_object *ref = lean_st_mk_ref(value);
    lean_object *copy = lean_st_ref_get(ref);
    CHECK(copy == value && lean_internal_get_rc(copy) == 2);
    lean_object *projected = lean_st_ref_get_field(ref, 0);
    CHECK(projected == field && lean_internal_get_rc(projected) == 2);

    CHECK(lean_st_ref_put(ref, lean_box(0)) == lean_box(0));
    CHECK(lean_is_exclusive(copy));
    lean_dec(copy);
    CHECK(lean_is_exclusive(projected));
    lean_dec(projected);

    CHECK(lean_st_ref_swap(ref, lean_box(1)) == lean_box(0));
    CHECK(lean_st_ref_take(ref) == lean_box(1));
    CHECK(lean_st_ref_put(ref, lean_box(2)) == lean_box(0));
    CHECK(lean_st_ref_get(ref) == lean_box(2));
    lean_dec(ref);
    return 0;
}

int main(int argc, char **argv) {
    lean_initialize_runtime_module();
    if (argc == 1)
        return check_ownership();

    CHECK(argc == 2);
    lean_object *ref = lean_st_mk_ref(lean_box(0));
    CHECK(lean_st_ref_take(ref) == lean_box(0));
    if (strcmp(argv[1], "get") == 0)
        lean_st_ref_get(ref);
    else if (strcmp(argv[1], "get_field") == 0)
        lean_st_ref_get_field(ref, 0);
    else if (strcmp(argv[1], "take") == 0)
        lean_st_ref_take(ref);
    else if (strcmp(argv[1], "swap") == 0)
        lean_st_ref_swap(ref, lean_box(1));
    else
        return 2;
    return 0;
}
