# The five-digit base-5 analogue

Related decimal question: [OEIS A292569](https://oeis.org/A292569). This is a separate finite theorem; it does not imply a counterexample to the decimal question, or rule out a longer base-5 summand.

Let P(n) mean every digit 0, 1, 2, 3, 4 occurs in the ordinary base-5 representation of n (no leading zeros). Among 0 ≤ n < 5^5 satisfying P(n), the numbers for which there is no w < 5^5 with P(w) and P(n+w) are exactly 1366 = 20431₅ and 1398 = 21043₅. The sum itself may have six digits. There are 4×4! = 96 admissible inputs; 94 have witnesses.

`BaseFiveComplete.lean` proves `BaseFive.exact_exceptions` over `Nat.digits`. It partitions 0,…,3124 by the first two positions (including leading zeros for this partition only), with 125 numbers per block. There are independent negative checks for both exceptions and explicit per-block witnesses for all other admissible inputs. The tactic `decide` is kernel checked; no external script, native evaluation or axiom is required. To check from the existing Lean 4.33.1 + Mathlib project, run `lake env lean -j1 -M1300 <path to BaseFiveComplete.lean>`. Final axiom audit: propext, Classical.choice, Quot.sound.

Why odd bases behave differently: in odd base b≥3, an exactly b-digit representative containing all digits has digit sum b(b−1)/2, congruent to (b−1)/2 modulo b−1. Hence the sum of two such representatives has residue zero. If their sum contains all digits, it cannot have b digits. It must have b+1 digits with exactly one repeated digit, and that digit must be (b−1)/2 by the same residue calculation. This gives a necessary condition, not a full proof of the finite base-5 classification.

## Reproduction

With Node.js 20+ and no npm dependencies, run `node generate.cjs <empty-output-directory> --compare`. This independently enumerates the valid five-digit inputs and all candidate summands for each negative case, then rebuilds the Lean source byte for byte from the included template. `witnesses.json` lists the 94 pairs and the two exceptions in decimal integer notation. Arithmetic-only comparisons (not Lean theorems): all 4 three-digit base-3 and all 4,320 seven-digit base-7 inputs have a witness.

The checked Lean executable was 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Lean source SHA-256: 732f6287ef5116f64545aee83abe4fd34f9c9df1e2cfb12755bce519426acf71.
