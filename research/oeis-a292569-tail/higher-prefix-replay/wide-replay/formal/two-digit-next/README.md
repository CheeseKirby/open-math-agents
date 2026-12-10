# A292569 H2: kernel-checked pairs {0,2}, {0,3}, {0,4}

These standalone Lean modules prove the sufficient H2 mask condition for each of
the three exact digit sets shown above. Decimal words always have ten padded
columns, so leading zeros count. Both digits must occur; constant words are
outside these three lemmas. Each pair has 1022 nonconstant position words and
18 pivot/tail tests per word. The checked addend panels are the four entries
for masks 5, 9, and 17 in the fixed-panel table at commit
`5810e86bb900e7b0d0ec0d1a10814e5820b1b7b0`.

The generic module proves decimal decoding and soundness of the Boolean check.
The pool modules independently check strict addend bounds and pandigitality
using `Nat.digits`. Each pair has four decision files, with sixteen blocks of
sixteen integer indices each. The final module joins them and prints its
axiom dependencies. The decision proofs use ordinary Lean `decide`, not
`native_decide`. This does not prove the remaining digit sets or all of H2.

For reproducibility, put these source files together and run this from the
directory in a compatible Lean/Mathlib environment (the development version
used was Lean 4.33.1). The current directory must be on `LEAN_PATH`, along
with the Mathlib library directories.

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --threads=1 -o A292569TwoDigitsGeneric.olean A292569TwoDigitsGeneric.lean
for pair in 02 03 04; do
  stem="A292569Pair$pair"
  for m in "${stem}Pool" "${stem}Part0" "${stem}Part1" "${stem}Part2" "${stem}Part3" "$stem"; do
    lean --threads=1 -o "$m.olean" "$m.lean" || exit
  done
done
```

