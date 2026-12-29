#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
echo "Building and rerunning local search"
"${CXX:-g++}" -std=c++17 -Wall -Wextra -O3 search.cpp -o "$d/search"
"$d/search" 29 > "$d/planar211.txt"
"$d/search" 30 > "$d/planar218.txt"
cmp planar211.txt "$d/planar211.txt"
cmp planar218.txt "$d/planar218.txt"
echo "Rechecking every vector and regenerating formal certificates"
python3 planar.py "$d" > "$d/planar.log"
for f in planar.log planar211.csv planar218.csv Square26.lean Square27.lean; do cmp "$f" "$d/$f"; done
echo "Regenerating the two one-dimensional exclusions"
cp FactorProof/generate.py "$d/"
(cd "$d" && python3 generate.py)
for f in FactorProof/Checks*.lean FactorProof/Roots.lean; do cmp "$f" "$d/$(basename "$f")"; done
echo "Checking the ternary repair curves"
python3 examples.py > "$d/examples.txt"
cmp examples.txt "$d/examples.txt"
echo "Enumerating small cases of the dense theorems"
python3 dense_check.py > "$d/dense_check.txt"
cmp dense_check.txt "$d/dense_check.txt"
echo "All regenerated files agree byte for byte."
