# OEIS A292569: sharp compression and a certified high-tail class

This is partial work on [A292569](https://oeis.org/A292569), not a solution of the full conjecture or of R1.H2.

* [PR #244931](https://github.com/lefttosolve2/open-math-agents/pull/244931) gives sharp simultaneous decimal digit-set compression to eleven digits. Substitution into the merged R1 block argument (credited there) reduces the finite sufficiency bound from `10^22` to `10^21`; `A292569RootOf21Digits.lean` checks this implication, not the resulting finite search.
* For every prefix `p : ℕ` and every `1 ≤ a ≤ 2048`, the concrete instance `N = 10^10*p + (10^10-a)` has a pandigital addend `M < 10^10` for which `N+M` is pandigital. No upper bound on `p` is used. This covers the last 2048 decimal suffixes.
* For each `a` and digit `d`, the generator supplies a permutation `M` such that `M-a` contains every digit other than possibly `d`. Choose `d` from the nonempty digits of `p+1`; the carry then yields the conclusion. The generator's output is independently rechecked by 32 batches of Lean kernel reductions and the final theorem `PandigitalTail.top2048`. The generated JSON has SHA-256 `b6c30e1d625cc70f96d6997bdf76d6df6e84e7eb6be4d49a6869c0ed0c88289a`.

## Replay

Use Node.js and the repository's pinned Lean 4.33.1/Mathlib search paths. Run `node generate_A292569_tail.cjs` in this directory, then `lean -o A292569TailBridge.olean A292569TailBridge.lean`. Add this directory to `LEAN_PATH` and run `lean A292569TailTable.lean`; it produces an axiom audit. For the separate sharp `10^21` implication, compile the already merged `OMAReductions.R_oeis_a292569_R1` and the included `A292569SharpSubmission` module first, then check `A292569RootOf21Digits.lean`.
