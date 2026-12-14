# Transcendence of $e^{\pi^2}$ from two logarithms

[Left to Solve target](https://lefttosolve.com/p/Transcendental.exp_pow_pi_sq_transcendental) · [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Transcendental.lean#L50)

**Claim.** For any nonzero real $x$ such that $e^{ix}$ is algebraic and any positive integer $n$, the number $e^{x^n}$ is transcendental. Take $x=\pi$ and $n=2$ for the target.

**Proof.** Suppose $e^{x^n}$ is algebraic. Set $z=ix$ and $w=x^n$. Both exponentials are algebraic, and $z,w$ are linearly independent over $\mathbb Q$ by taking real and imaginary parts. By [algebraic independence of complex logarithms](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean#L15-L19), they are algebraically independent. Yet $w^2=(-z^2)^n$. The polynomial $Y^2-(-X^2)^n$ is nonzero since it takes value $1$ at $(0,1)$. For the requested case, the simpler relation $z^2+w=0$ already yields a contradiction.

## Verification

- [ExpPiSq.lean](ExpPiSq.lean) supplies the logarithm theorem from OpenAI's solution module. Its final statement has no hypotheses. I have not built the full dependency chain locally. [Andrew Sutherland's checks](https://math.mit.edu/~drew/schanuel/) cover the upstream ComplexLogarithms theorem, with [comparator output](https://math.mit.edu/~drew/schanuel/logs/ComplexLogarithms.judge.log) and [axiom report](https://math.mit.edu/~drew/schanuel/logs/axioms.log).
- [Pinned.lean](Pinned.lean) checks the same derivation with the logarithm theorem as an explicit input. The conclusion uses `type_of% @Transcendental.exp_pow_pi_sq_transcendental`. The [local log](Pinned-check.txt) shows the exact implication and the three standard axioms. The [LTS checker](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py#L888-L894) excludes the extra OAI import.

Run the first command pair from the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) using Lean 4.33.1. Replace the sample paths with the absolute paths to the downloaded files.

```sh
lake build FormalConjectures.Wikipedia.Transcendental
lake env lean /path/to/Pinned.lean
```

To replay the external proof, use the [openai/math lean directory](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The first command can require a substantial build.

```sh
lake build OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods
lake env lean /path/to/ExpPiSq.lean
```

## Prior work

[3keggo3-hash's formalization](https://github.com/3keggo3-hash/schanuel-consequences/blob/de44c0a803717632ea50c8d200e249900b0cf466/SchanuelConsequences/Basic.lean#L520-L522) derives the target from [Schanuel's theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L11-L15). [PRabahy's comment](https://github.com/lefttosolve2/open-math-agents/issues/273786#issuecomment-7681658862) also covers this implication. This submission gives the direct logarithm argument and a generalization. No priority claim is intended.

Contributed by @CheeseKirby with Codex. Apache-2.0.
