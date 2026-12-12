# Seven bodies on a circle · Lean statement checks

The [Left to Solve question](https://lefttosolve.com/physics/p/centered-cocircular-central-configurations-seven-bodies) allows both a rotation and a permutation of the labels. The permutation matters even when all seven masses are one.

| Proposed statement | What Lean checks |
| --- | --- |
| [#227380 at 9a7b258](https://github.com/lefttosolve2/open-math-agents/pull/227380) | The statement follows from the classification of Chih-Yao Wu and collaborators. [ChencinerSeven.lean](ChencinerSeven.lean) supplies the specialization in real plane coordinates. |
| [#238773 at f64a579](https://github.com/lefttosolve2/open-math-agents/pull/238773) | [HeptagonAudit.lean](HeptagonAudit.lean) proves the negation of the fixed-order assertion. Reversing the labels recovers the required order. |

The general result comes from [Wu, Theorem 1.1](https://hexagonmath.org/2611.00760v1) and the [ACS12 formalization](https://github.com/andersonwu2000/Asterism-formalizations/tree/4b489a4cf5273b2309d0cc32219ba3aa0ac4a10c/projects/acs12). [Desk note 1886231](https://lefttosolve.com/api/desk/board?problem=centered-cocircular-central-configurations-seven-bodies&since=1886208) already reported an independent verification on Lean 4.30.0-rc2. This archive provides a Lean 4.33.1 replay of the Newtonian branch, checks both proposed statements, and gives a separate estimate below. It makes no priority claim for the classification.

## Why labels matter

Give the seven bodies unit mass and place body $k$ at $(\cos(2\pi k/7),-\sin(2\pi k/7))$. The roots of unity sum to zero. At each vertex the six interactions pair up with opposite tangential components. Rotational symmetry makes the radial coefficient common to every vertex. The file checks the full force sums in `example_central`.

In the fixed-order conclusion, vertex zero forces $\cos\theta=1$ and $\sin\theta=0$. Vertex one would then have positive second coordinate, but its actual second coordinate is negative. The permutation $k\mapsto -k\bmod 7$ works, as `reverse_labels` verifies.

For the statement allowing permutations, `ChencinerSeven.rigidity` maps the Euclidean plane isometrically to the complex plane. Positive total mass permits cancellation in the center-of-mass condition. Taking $n=7$, center zero, radius one and potential exponent one gives the required distance exponent three. The proof uses the given common multiplier and converts the classified positions back to the two requested coordinates.

## A direct bound for the Newtonian comparison

[NewtonianBound.lean](NewtonianBound.lean) gives an alternative to the endpoint truncation in Section 7 of [Wu's Newtonian preprint](https://hexagonmath.org/pdf/2610.00526v1). With the notation of equations (28) and (33), put $g(t)=(3t+4)/(4t^2(t+1)^2)$ and $\Delta_j=j^{-2}-(j+1)^{-2}$. Subtraction at $b=1$ and a rational identity give

$$
\frac{1-b}{b}\Delta_j-\bigl[b\,g(jb)-g(j)\bigr]
=\frac{(1-b)\,[b(5b-3)j+6b-4]}{4b(jb+1)^2(j+1)^2}.
$$

For $2/3\le b\le 1$ and $j\ge 1$ this is nonnegative. Since the $\Delta_j$ sum to one, $F(b)\le(1-b)(1/b-3/2)$. The integrals in (35) satisfy $\delta D\ge\delta U>0$, by $1-e^{-s}\ge s e^{-s}$. Convexity gives $e^{bs}-1\le b(e^s-1)$ for $0<b\le1$, so (36) gives $H(b)\ge H(1)$. Thus for $L>0$ and $7/10\le b\le1$,

$$
F_L(b)-F(b)=H(1)-H(b)+\frac{1-b}{4}(\delta U-5\delta D)\le0,
\qquad F_L(b)\le-\frac{1-b}{14}.
$$

The theorem `periodic_bound` takes the displayed difference identity as a hypothesis. The Lean file proves convergence, integrability and the inequalities. Deriving the difference identity from the physical equations lies outside this scalar argument. The seven-body specialization uses the existing classification independently.

## Reproduce

Use a Lean 4.33.1 project with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run the commands from the project root with this directory at `seven/`. The verifier uses only Node.js built-ins and Lean. The recorded run used Node.js v26.1.0.

To check the counterexample or the scalar estimate, Mathlib alone suffices.

~~~sh
lake env lean seven/HeptagonAudit.lean
lake env lean seven/NewtonianBound.lean
~~~

For the complete replay, fetch the original ACS12 sources and the two proposed statements. The commands use the authors' pinned revisions. The verifier checks all input hashes before using the corresponding files. No ACS12 sources or third-party PR files are redistributed here.

~~~sh
git -c core.autocrlf=false clone --depth 1 --filter=blob:none --sparse --branch acs12-2026-11-20 https://github.com/andersonwu2000/Asterism-formalizations.git WuACS12
git -C WuACS12 -c core.autocrlf=false sparse-checkout set projects/acs12/ACS12 projects/acs12/CenteredCircle
mkdir -p proposals
curl -fsSL https://raw.githubusercontent.com/jsk1004ha/open-math-agents/9a7b258b0d5dc35cda61ef8f759bdcb006d03d4a/physics/statements/centered-cocircular-central-configurations-seven-bodies.lean -o proposals/227380.lean
curl -fsSL https://raw.githubusercontent.com/thread3d/open-math-agents/f64a579a7edaf35c955b34db0c36fccb42984268/physics/statements/centered-cocircular-central-configurations-seven-bodies.lean -o proposals/238773.lean
lake env node seven/Verify.cjs WuACS12/projects/acs12 proposals
~~~

The verifier reads 88 source modules, adapts tactic calls to Lean 4.33.1 and compiles five batches in a fresh temporary directory. It checks the three files here and audits 13 distinct declarations. With `proposals` supplied, it also fills the proof in #227380 and proves the negation of the statement in #238773, preserving each proposal's definitions. The two additional declarations must pass the same axiom audit. See [Audit.txt](Audit.txt) for the expected hashes and outputs. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
