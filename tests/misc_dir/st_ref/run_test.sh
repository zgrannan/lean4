leanc ${LEANC_OPTS-} -DNDEBUG -o st_ref.produced st_ref.c
run ./st_ref.produced

unset LEAN_ABORT_ON_PANIC
for op in get get_field take swap; do
  capture_exit 1 ./st_ref.produced "$op"
  check_out_contains 'INTERNAL PANIC: null reference read'
done
