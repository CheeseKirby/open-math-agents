# A292569 H2: all padded decimal words beginning 025

This research archive verifies **5,040** cases of the exact official H2 predicate. The cases are the ten-position decimal words beginning `025` followed by a permutation of `[1,3,4,6,7,8,9]`. Each has a ten-digit pandigital addend and a pandigital sum below `10^10`. The same witness satisfies all admissible H2 pivot/tail cases for its word. This verifies 45,360 word/pivot/tail combinations, since the presence of digit 9 leaves only the false-tail case.

This is not a proof of all leading-zero inputs, of complete H2, or of the original conjecture. It is not an upstream proof submission. The disjoint `012` and `024` branches are not included here.

## Replay

Download `a292569-padded-025.zip` and check the SHA-256 in `SHA256SUMS`. Use Lean **4.33.1** and the existing Left to Solve verification environment. The required module is `OMAReductions.R_oeis_a292569_R1_H2_R1` and its dependencies; the exact official source blob for that module is [8785a414a33ce8b3e7ce6ab2cb18d259cc78f389](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/8785a414a33ce8b3e7ce6ab2cb18d259cc78f389). Check the official source with `git hash-object reductions/oeis-a292569.R1.H2.R1.lean`, then build it with the normal upstream cache/setup. The archive does not bundle upstream modules or Mathlib.

From the extracted directory, append the current directory to the verification environment's `LEAN_PATH` (preserving all paths needed by the imported module). Then run the following sequentially:

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for n in 1 3 4 6 7 8 9; do
  lean --threads=1 -o "Packed025$n.olean" "Packed025$n.lean" || exit 1
done
lean --threads=1 -o Packed025All.olean Packed025All.lean
```

For PowerShell, use the native path separator `;` instead of `:`; the same Lean arguments apply. The theorem `OMA.R_oeis_a292569_R1_H2_R1.leading025_h2` is printed with its kernel axiom audit at the end. The seven source slices enumerate the actual Lean permutation order, check exact bit counts, character range and palette index bounds, and verify each reconstructed witness and integer sum. The final Lean audit uses only `propext`, `Classical.choice`, and `Quot.sound`. See the archive's `LEAN-RECEIPT.txt` and `SOURCES.sha256`. No precompiled proof objects are included.

