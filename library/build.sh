#!/usr/bin/env bash
# Build the FlagAlgebra modules against formal-conjectures' Mathlib.
# usage: library/build.sh <path-to-formal-conjectures> [Module ...]
set -euo pipefail
FC="$1"; shift
L="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$L/.build/FlagAlgebra"
MODS=("${@:-Averaging Blowup Positivity Products}")
for m in ${MODS[@]}; do
  (cd "$FC" && LEAN_PATH="$(lake env printenv LEAN_PATH):$L/.build" lake env lean --root="$L" \
     -o "$L/.build/FlagAlgebra/$m.olean" "$L/FlagAlgebra/$m.lean")
  echo "built FlagAlgebra.$m"
done
