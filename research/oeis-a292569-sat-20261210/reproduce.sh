#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "$0")" && pwd)"
: "${LEAN_PATH:?Set LEAN_PATH to compiled Mathlib dependencies; tested Lean 4.33.1}"
work="$(mktemp -d)"
# Work only in the newly created directory; leave outputs to support inspection.
printf 'Temporary verification directory: %s\n' "$work"
cp -a "$root/src/." "$work/"
cp -a "$root/upstream/." "$work/"
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
for mod in OMAStatements/S_oeis_a292569 OMAReductions/R_oeis_a292569_R1 \
  OMAReductions/R_oeis_a292569_R1_H2_R1 A292569TwoDigitsGeneric A292569MaskPairs \
  A292569AvoidDP A292569NFA A292569NFAWords A292569SATSemantic A292569SATStructure \
  A292569SATBind A292569SATLink; do
  lean --threads=1 -o "$mod.olean" "./$mod.lean"
done
for mod in A292569SATProof A292569SATFour A292569SATOfficial; do
  lean --threads=1 "./$mod.lean"
done
if command -v node >/dev/null; then
  node "$root/tools/A292569SAT-small-replay.cjs"
fi
