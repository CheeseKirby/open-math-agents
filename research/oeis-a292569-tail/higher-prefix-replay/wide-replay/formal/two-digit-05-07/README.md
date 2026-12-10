# A292569 H2: kernel-checked pairs {0,5}, {0,6}, {0,7}

These Lean modules prove the exact-digit-set sufficient H2 mask condition for
the three pairs above. Leading zeros count: words always have ten columns. Both
digits must occur, so constant words are not part of these results. Each pair
has 1022 nonconstant position words and 18 pivot/tail tests per word.
The addends come from masks 33, 65, and 129 in the fixed-panel table at commit
`5810e86bb900e7b0d0ec0d1a10814e5820b1b7b0`.

The shared checker is `../two-digit-next/A292569TwoDigitsGeneric.lean`, previously
archived at commit `36b56bf340c94f71c82d034b0a6bd2bef8371379`.
Each pool module validates bounds and pandigitality using `Nat.digits`; the four
part modules reduce every query via ordinary kernel `decide`. The final
modules join the blocks and print axioms. These are three additional slices,
not a complete proof of H2.

For verification, copy the shared source and these Lean sources into the same
directory, with Lean 4.33.1 and compatible Mathlib libraries on `LEAN_PATH`, then run:

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --threads=1 -o A292569TwoDigitsGeneric.olean A292569TwoDigitsGeneric.lean || exit
for pair in 05 06 07; do
  stem="A292569Pair$pair"
  for m in "${stem}Pool" "${stem}Part0" "${stem}Part1" "${stem}Part2" "${stem}Part3" "$stem"; do
    lean --threads=1 -o "$m.olean" "$m.lean" || exit
  done
done
```

