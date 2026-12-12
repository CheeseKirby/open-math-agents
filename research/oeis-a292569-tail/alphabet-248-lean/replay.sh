#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to prebuilt official OMA and pinned Mathlib dependencies}"
LEAN=${LEAN:-lean}
case "$(uname -s)" in MINGW*|MSYS*) root=$(pwd -W);sep=';' ;; CYGWIN*) root=$(cygpath -m "$PWD");sep=';' ;; *) root=$PWD;sep=':' ;; esac
mkdir -p .replay-build
export LEAN_PATH="$root/.replay-build${sep}${LEAN_PATH}"
"$LEAN" --version
for n in A292569LocalColumns A292569Alphabet248Proof A292569Alphabet248Leading8 A292569Alphabet248All; do
  "$LEAN" --threads=1 -o ".replay-build/$n.olean" "$n.lean" | tee ".replay-build/$n.log"
  if grep -q 'sorryAx' ".replay-build/$n.log"; then exit 1; fi
done
