#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -Fq "version 4.19.0,"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
check_module() {
  echo "Checking $1"
  lean -j1 -DwarningAsError=true -o "$LEAN_PATH/$1.olean" "$1.lean"
}
export -f check_module
base=(Lift Extend Lower Dense Nominal Short General Plane PanelCheck)
parts=(Checks0{0..9} Checks10)
factors=(Kernel Sound "${parts[@]}" Attainment Roots Results)
(
  cd FactorProof
  check_module Kernel
  check_module Sound
  printf '%s\n' "${parts[@]}" | xargs -n1 -P "${JOBS:-2}" bash -c 'check_module "$1"' _
  check_module Attainment
  check_module Roots
  check_module Results
) &
fpid=$!
for m in "${base[@]}"; do check_module "$m"; done
wait "$fpid"
check_module Cartesian
check_module Square26 &
spid=$!
check_module Square27
wait "$spid"
lean --run Replay.lean "${base[@]}" "${factors[@]}" Cartesian Square26 Square27
