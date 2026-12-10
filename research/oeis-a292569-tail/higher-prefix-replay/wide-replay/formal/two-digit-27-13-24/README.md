# A292569 H2: exact nonzero digit pairs {2,7}, {1,3}, {2,4}

The checked statements use the full ten padded columns and require both listed
digits to occur. Each exact pair contributes 1,022 words and 18,396 applicable
pivot/tail queries. These are three finite slices of H2, not the full theorem.

The panels are for masks 132, 10, and 20 in the fixed-panel table at commit
`5810e86bb900e7b0d0ec0d1a10814e5820b1b7b0`. Their sizes are 2, 3 and 3.
The generic checker source is `../two-digit-next/A292569TwoDigitsGeneric.lean`
from commit `36b56bf340c94f71c82d034b0a6bd2bef8371379`.
The pool files use `Nat.digits` to check pandigitality; each of four parts
uses kernel `decide`, and each final module prints its axioms.

Copy that shared source and the Lean files into one directory, ensure that both
the directory and the Mathlib libraries are on Lean's search path, then run
with Lean 4.33.1:

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --threads=1 -o A292569TwoDigitsGeneric.olean A292569TwoDigitsGeneric.lean || exit
for pair in 27 13 24; do
  stem="A292569Pair$pair"
  for m in "${stem}Pool" "${stem}Part0" "${stem}Part1" "${stem}Part2" "${stem}Part3" "$stem"; do
    lean --threads=1 -o "$m.olean" "$m.lean" || exit
  done
done
```

