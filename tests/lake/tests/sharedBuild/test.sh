#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ../common.sh
[[ $UNAME == Linux ]] || exit 0

project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT
lean --run Priority.lean "$project" 2>&1 | tee "$project/ordinary.log"
grep -Fq -- "lean Worker.lean --setup $project/short.json" "$project/ordinary.log"
grep -Fq -- "lean -j2 Worker.lean --setup $project/override.json" "$project/ordinary.log"
lean --shared-build lean --run Priority.lean "$project" 2>&1 | tee "$project/worker.log"
grep -Fq -- "lean --shared-worker Worker.lean --setup $project/base.json" "$project/worker.log"
grep -Fq -- "lean --shared-worker -j1 Worker.lean --setup $project/short.json" "$project/worker.log"
grep -Fq -- "lean --shared-worker -j1 -j2 Worker.lean --setup $project/override.json" "$project/worker.log"
grep -Fq -- "lean --shared-worker Worker.lean --setup $project/idle.json" "$project/worker.log"
cp -r lakefile.lean plugin Shared "$project"
cd "$project"
export LAKE_ARTIFACT_CACHE=false
build=("$LAKE" -Kci=true --fail-fast build)
shared=(lean --shared-build "${build[@]}")

reject() {
  local diagnostic=$1
  shift
  test_cmd_fails "$@" | tee output
  match_text "$diagnostic" output
}

for mode in ordinary shared; do
  command=("${build[@]}")
  if [[ $mode == shared ]]; then command=("${shared[@]}"); fi
  reject 'section variable rejected by test plugin' "${command[@]}" +Shared.Lint
  if [[ $mode == shared ]]; then
    grep -Eq 'shared Lean: [1-9][0-9]* workers, [1-9][0-9]* reused imports, [1-9][0-9]* with plugins' output
  fi
  reject 'Type mismatch' "${command[@]}" +Shared.Dependent
  test_exp ! -e .lake/build/lib/lean/Shared/Dependent.olean
  reject 'Unknown identifier `Lean.Environment`' "${command[@]}" +Shared.Invisible
  reject 'Lean exited with code 3' "${command[@]}" +Shared.Exit
  "${command[@]}" +Shared.Proof +Shared.Result
  if [[ $mode == ordinary ]]; then
    sha256sum .lake/build/lib/lean/Shared/{Proof,Commute,Result}.{olean,olean.server,olean.private,ilean,ir,ir.sig} \
      .lake/build/ir/Shared/{Proof,Commute,Result}.c > checksums
    "$LAKE" -Kci=true clean sharedBuild
  else
    sha256sum --check checksums
    "$LAKE" -Kci=true --no-build build +Shared.Proof +Shared.Result
  fi
done

# Both workers must be running before we interrupt only the shared parent.
cp Shared/{Slow,Other}.lean
export LEAN_NUM_THREADS=4
"${shared[@]}" +Shared.Slow +Shared.Other &
parent=$!
shopt -s nullglob
deadline=$((SECONDS + 30))
while (( SECONDS < deadline )); do
  workers=(*.worker)
  if (( ${#workers[@]} == 2 )); then break; fi
  kill -0 "$parent"
  sleep 0.1
done
kill -TERM "$parent"
if wait "$parent"; then
  echo 'Interrupted build succeeded'
  exit 1
fi
test_exp "${#workers[@]}" -eq 2
for worker in "${workers[@]}"; do
  test_exp ! -e "/proc/${worker%.worker}"
done
