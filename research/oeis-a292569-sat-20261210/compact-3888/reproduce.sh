#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "$0")" && pwd)"
: "${LEAN_PATH:?Set LEAN_PATH to compiled Mathlib dependency roots}"
work="$(mktemp -d)"
printf 'Temporary verification directory: %s\n' "$work"
cp -a "$root/src/." "$work/"
cp -a "$root/upstream/." "$work/"
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
for mod in OMAStatements/S_oeis_a292569 OMAReductions/R_oeis_a292569_R1 \
  OMAReductions/R_oeis_a292569_R1_H2_R1 A292569TwoDigitsGeneric A292569MaskPairs \
  A292569AvoidDP A292569NFA A292569NFAWords A292569SATCompactLogic; do
  lean --threads=1 -o "$mod.olean" "./$mod.lean"
done
lean --threads=1 ./A292569SATCompactDecimal.lean
