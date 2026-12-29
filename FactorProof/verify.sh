#!/usr/bin/env bash
# From a clean directory, check the proof and replay its declarations.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -Fq "version 4.19.0,"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
compile() {
  echo "Checking $1"
  lean -j1 -o "$LEAN_PATH/$1.olean" "$1.lean"
}
export -f compile
compile Kernel
compile Sound
files=(Checks[0-9][0-9].lean)
parts=("${files[@]%.lean}")
printf '%s\n' "${parts[@]}" | xargs -n1 -P "${JOBS:-2}" bash -c 'compile "$1"' _
compile Attainment
compile Roots
compile Results
lean --run Replay.lean Kernel Sound "${parts[@]}" Attainment Roots Results
