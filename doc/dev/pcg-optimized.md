# The `pcg-optimized` branch

On Linux, run `lean --shared-build lake build …` to preload standard library imports
once per build. Each module gets a separate worker that loads project imports and
plugins. The final summary counts workers that reused imports, including those
with plugins. Plain `lake build` leaves sharing off.

## Linux builds

The `PCG toolchain` workflow builds with GCC for x86_64 and aarch64 (ARMv8.2-A).
On pushes to this branch or a dispatch with `pgo=auto`, it uses the recorded GCC
and LLVM BOLT profiles when available. It runs the `elab`, `elab_fail`, `compile`
and `docparse` tests before publishing `pcg-lean-linux_<arch>`. The installed
`leanc` uses the system C compiler. With `LEAN_STANDALONE=ON`, the toolchain
includes the static libraries `leanc` links (`libuv.a`, `libssl.a` and `libcrypto.a`).

## Refresh the profiles

Make compiler changes in `src/`. Never edit `stage0/` by hand. Both GCC builds
use `$GITHUB_WORKSPACE/build` because GCC records absolute object paths.
For local GCC profiling, see `script/pcg_pgo.sh`.

For each round, run `PCG toolchain` with `pgo=auto` and the instrumentation mode
for the **same Lean commit**. After both builds succeed, pin that full SHA in
`formalization/pcg-lean-rev` in `pcg-docs` and set `formalization/lean-toolchain`
to `pcg-lean-` followed by its first 12 hex digits. On that PCG branch, dispatch
`Lean PGO profile` with the same SHA as `instrumented_rev`. It prepares the
modules in `formalization/scripts/pgo-train-modules.txt` with the ordinary build
and trains shared workers with the CI linter plugin.

1. **GCC** — Use `pgo=instrument`. From both `pgo-profile_<arch>` artifacts,
   commit `script/pgo/profile-<arch>.tar.xz` and record the instrumented SHA in
   `script/pgo/profile-rev`. Remove any old BOLT profiles in that commit.
   Otherwise, `pgo=auto` applies them to the new GCC build.
2. **BOLT** — Repeat the process on the commit containing the new GCC profiles,
   using `pgo=bolt-instrument`. BOLT instruments the functions GCC marks hot in
   `libleanshared.so`. Commit both `script/pgo/bolt-<arch>.fdata.xz` files from
   the new artifacts. Leave `script/pgo/profile-rev` unchanged.

Build the final commit with `pgo=auto` and update both PCG pins to that build.

## Changes in `pcg-optimized-4.36-rc1`

That branch combined Lean v4.36.0-rc1 with the 24 commits from `pcg-optimized` at
`57e46a766d502ca15b86ed2457d6701b33d051e2`. The import changes used 4.36's
`SearchPath.findRootWithExt`. The interpreter retained 4.36's frame sizing,
return-type handling, and diagnostics for unreachable IR bodies.

| Commit | Effect |
| --- | --- |
| `IO.appPath` uses the `readlink` length | The result was not NUL-terminated; under valgrind it contained stale bytes and broke every file that compiles a definition. |
| Import resolves the search path entry once per root package | Importing probed every search path entry for every module (about 40k failing `stat` calls per process, which also serialize on directory locks when many `lean` processes run). |
| `lean_mark_persistent` / `lean_mark_mt` skip scalars and persistent objects before the worklist | Fewer worklist operations during import. |
| Compiled form for persistent IR declarations in the interpreter | Imported IR is decoded once per thread; callees and partial applications are resolved once. The values of constants stay per interpreter, because a constant can be a closure over the interpreter's environment. `LEAN_IR_NO_COMPILE=1` disables it, `LEAN_IR_COMPILE_THRESHOLD=n` compiles on the n-th call. |
| `FixedParams` finds the mutual block of a call by hash | The analysis scanned every declaration of the block for every application. |
| `replace_rec_fn` takes the callback as a template parameter and uses an open-addressing cache | `instantiate`, `abstract`, ... no longer go through `std::function` and `std::unordered_map`. |
| `lean.skipIlean` (opt-in) | Writes `.ilean` files without references and declarations. |

## Measurements of the 4.35.0 toolchain

The 4.35.0 version produced the same `.olean`, `.ilean`, `.c`, and message output as upstream
v4.35.0, apart from the githash in the `.olean` header, across 1306 modules. It passed 3816 tests
in the `elab`, `elab_fail`, `compile`, and `docparse` piles. The measurements that follow are for
that version.

Callgrind instruction counts (`valgrind --tool=callgrind`, one `lean` invocation per module as Lake
runs it, imports and options from the module's `.setup.json`):

| Module | v4.35.0 (gcc build) | `pcg-optimized` + PGO (local build) |
| --- | --- | --- |
| `MIR.SwitchInt` (import dominated) | 1.760 G | 1.299 G (−26%) |
| `Core.Doc.Interp.Resolve` | 9.555 G | 8.470 G (−11%) |
| `Properties.RuntimeBorrowCompleteness.Provenance.Internal` (tactics) | 11.149 G | 9.699 G (−13%) |
| `PCG.Owned.OwnedState` (interpreter heavy) | 23.096 G | 14.012 G (−39%) |
| `Core.Dsl.DefCoe` (code generation heavy) | 30.663 G | 23.282 G (−24%) |

The official toolchain (clang) executes about 4% fewer instructions than the unmodified gcc build.

Clean `lake build Runtime Core Export MIR PCG OpSem Properties Presentation Frame SubView Spec`
(1447 jobs, 32 cores, dependencies prebuilt): official toolchain 253 s, 291 s, 305 s; this
toolchain 183 s, 170 s, 166 s.

The toolchain that the workflow builds (GCC 13, aarch64) executes 4-6% fewer instructions with the
profile than without it, and uses 8-10% less user CPU time (minimum of five runs):
`PCG.Owned.OwnedState` 2.14 s to 1.93 s, `Core.Dsl.DefCoe` 3.22 s to 2.95 s,
`Core.Doc.Interp.Resolve` 1.33 s to 1.20 s. The local PGO build above (GCC 15) saves 13-17%.
