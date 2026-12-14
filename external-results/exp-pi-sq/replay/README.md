# An unconditional Lean kernel proof for exp(π²)

[Target](https://lefttosolve.com/p/Transcendental.exp_pow_pi_sq_transcendental#lean) · [Public verification record 2605134](https://lefttosolve.com/api/desk/board?problem=Transcendental.exp_pow_pi_sq_transcendental&since=2605133)

The final declaration checked by the kernel is equivalent to the following source in the combined environment.

```lean
theorem ExpPiSq.exp_pi_sq_unconditional :
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) :=
  ExpPiSq.pinned OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0}
```

**Mathematics.** Suppose $e^{\pi^2}$ were algebraic. Put $z=i\pi$ and $w=\pi^2$. Their exponentials are algebraic and $z,w$ are linearly independent over $\mathbb Q$, by real and imaginary parts. The complex logarithm theorem of OpenAI implies algebraic independence, contradicting $z^2+w=0$. For the generalization with $z=ix$, $w=x^n$ and $n>0$, the Lean argument uses $w^2=(-z^2)^n$.

**Scope.** This is an external verification record for a known result. See the [earlier proofs and credits](../README.md#prior-work). Left to Solve requires a self-contained, import-restricted source file for formal acceptance. The external checker and proof export here are separate from that submission format.

## What was checked

1. [JointImplication.lean](JointImplication.lean) defines the consequence on Lean 4.33.1. It uses `type_of%` on [the target at the pinned revision](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Transcendental.lean#L50), and checks the independent goal expression by reflexivity.
2. The proof of `LogAI.assembled` comes from [OpenAI's logarithm theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Headline.lean), as exported in [Evan Sinclair Smith's v1.2.0 certificate](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.2.0). Only the dependency closure of this theorem is selected. The source certificate was made on Lean 4.34.1.
3. [ReplayProof.lean](ReplayProof.lean) uses the logarithm certificate for shared library names, adds the pinned implication and its missing dependencies, then constructs the function application above. The assembled declaration uses the unchanged goal expression. The checker rejects unexpected axioms, unsafe and partial declarations, and rechecks the dependency graph in an empty Lean 4.33.1 kernel at trust level zero. The original LTS placeholder has no role in the proof.
4. The two Mathlib environments differ. In particular the raw expressions defining the auxiliary `algebraicClosure` differ across revisions. The checker uses the version that comes with the logarithm theorem. The direct comparisons for `Real.pi`, `Real.exp`, `Transcendental`, `IsAlgebraic` and `Complex.exp` all returned true for types and values. The combined replay does not require rebuilding the entire OpenAI project from source.
5. An independent Nanoda 0.4.17 run checked the exported proof and printed the unconditional theorem. The export includes generated declarations such as recursors. Its declaration count differs from the replay input count.

## Reproduce

Use Python 3.11+ with the `zstandard` package, Lean 4.33.1, and a checkout of [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib cache. Download these two inputs.

- [alaoglu-erdos-certificate.tar](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.2.0/alaoglu-erdos-certificate.tar)
- [lean4export.tar.gz](https://codeload.github.com/leanprover/lean4export/tar.gz/076e8e57707e813375e8f9da8bf989799ace9680)

Run the following from the pinned formal-conjectures root. Replace the paths with absolute paths, including a new output directory. [replay.py](replay.py) checks the archive, uncompressed proof, parser and exporter hashes. In the exporter only, it reads the replayed constants via the kernel's environment lookup. The parser and kernel checks are unchanged.

```sh
lake build FormalConjectures.Wikipedia.Transcendental
lake env python /path/to/replay.py "$PWD" /path/to/alaoglu-erdos-certificate.tar /path/to/lean4export.tar.gz /path/to/fresh-output
```

The output directory contains `kernel.log` and `joint.ndjson`. To repeat the independent check, create an empty `printed.txt` and save the following JSON as `config.json` next to it. From that directory, run `nanoda_bin config.json < joint.ndjson` in a shell supporting binary input redirection. The checker used for the receipt was the Nanoda executable in Lean 4.36.0 for Windows.

```json
{
  "use_stdin": true,
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "num_threads": 3,
  "stack_size_bytes": 134217728,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": [
    "ExpPiSq.exp_pi_sq_unconditional",
    "ExpPiSq.pinned",
    "OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled"
  ],
  "pp_output_path": "printed.txt",
  "unknown_pp_declar_hard_error": true,
  "print_axioms": true,
  "print_success_message": true,
  "pp_options": {
    "proofs": false,
    "notation": false,
    "width": 120
  }
}
```

## Reproduction result

The clean rebuild with the published module name `JointImplication` passed fresh-kernel replay for 132,589 declarations and Nanoda for 134,157 declarations. Its `joint.ndjson` SHA-256 is `f7d5e509accd2f70dbef63430a2021d00a2611a9c3adba18f962a451ae4c5473`. The initial run recorded below used the temporary module name `AltImp1`. A line-by-line comparison of the two exports found exactly six changes, all occurrences of the module name in name-table strings. The printed conclusion and the list of axioms were identical.

## Independent receipt

```json
{
  "sha256": "5117b3c3a6e5fd233c6550519cf1361e1b89ae3f15cdaf2ebac43e060cf832e1",
  "checker_sha256": "a76bed8bc1091842ea7f85996464687ca3945edc6f8194237bf6963503d2d31b",
  "seconds": 67.2330253124237,
  "checked": "Checked 134157 declarations with no errors",
  "targets": [
    "ExpPiSq.exp_pi_sq_unconditional",
    "ExpPiSq.pinned",
    "OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled"
  ],
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "pp_sha256": "d67e5dfba5dd50468b4f4266b9d23b3955ec760721c7cdeae89e24dbec719c6e"
}
```

The printer hides proof bodies in this output. The exported terms contain them.

```lean
theorem ExpPiSq.exp_pi_sq_unconditional : Transcendental Rat (Real.exp (HPow.hPow Real.pi (OfNat.ofNat 2))) := _

theorem ExpPiSq.pinned (logs :
    (forall (ι : Type 0) (ℓ : ι → Complex),
    (forall (i : ι), Membership.mem (algebraicClosure Rat Complex) (Complex.exp (ℓ i))) → LinearIndependent Rat
        ℓ →
    AlgebraicIndependent (Subtype (fun (x : Complex) => Membership.mem (algebraicClosure Rat Complex) x)) ℓ)) :
  Transcendental Rat (Real.exp (HPow.hPow Real.pi (OfNat.ofNat 2))) :=
  _

theorem OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{u} :
  OAI.NumberTheory.Transcendence.Exponential.LogAI :=
  _

axiom propext {a b : Sort 0} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Sort 0} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α
```

Sources and adaptations in this directory are distributed under Apache-2.0. Attribution for the upstream proof is to OpenAI and for the input certificate to Evan Sinclair Smith. The local proof and joint check were contributed by @CheeseKirby with Codex.
