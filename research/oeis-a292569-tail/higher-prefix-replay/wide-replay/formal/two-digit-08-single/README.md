# A292569 H2: exact pair {0,8} and all constant words

Both files and the four pair submodules were checked with Lean 4.33.1 using
ordinary kernel `decide` and Mathlib. For the exact pair {0,8}, both digits
must occur among the ten padded columns. This covers 1,022 words and 18,396
applicable pivot/tail tests. The constant-word theorem covers all ten constant
padded words, with 171 applicable tests (the all-nine word has no true-tail
queries). These results are restricted slices, not a proof of all H2.

The exact-pair panel is mask 257 from the public fixed-panel table at commit
`5810e86bb900e7b0d0ec0d1a10814e5820b1b7b0`. The constants share four verified
addends. The common checker is
`../two-digit-next/A292569TwoDigitsGeneric.lean` from
`36b56bf340c94f71c82d034b0a6bd2bef8371379`.

Copy that shared Lean source and these Lean files to the same directory in a
compatible Mathlib checkout, make the working directory available on
`LEAN_PATH`, then check the files in this order:

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for m in A292569TwoDigitsGeneric A292569SingleDigit A292569Pair08Pool \
         A292569Pair08Part0 A292569Pair08Part1 A292569Pair08Part2 A292569Pair08Part3 \
         A292569Pair08; do
  lean --threads=1 -o "$m.olean" "$m.lean" || exit
done
```

