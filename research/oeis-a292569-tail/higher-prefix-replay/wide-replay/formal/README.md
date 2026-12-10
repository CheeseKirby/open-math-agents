# Lean-checked decimal-certificate transfer

These Mathlib-only research files certify **transfer**, not **coverage**, for the A292569 high-prefix test.

- `DecimalColumnReplay.lean`: the fixed-width addition and carry/digit bucket permutation lemmas.
- `DecimalColumnReplayUnmarked.lean`: also permits unmarked bucket counts if the highest-column signature agrees explicitly.
- `A292569BucketH2.lean`: standalone extension for both versions of the same-pivot, same-tail H2 certificate transfer. It preserves the ten-digit addend, actual addition, final carry, and required digit masks.

Each Lean file is independently checkable with `lake env lean <file>` in a compatible Mathlib checkout. They overlap intentionally; check each as a standalone file rather than importing them together. The transfer theorems use the standard Lean axioms only; they do not verify that every high-prefix orbit has a representative certificate. The separate arithmetic replay is not claimed to be a complete Lean proof of A292569.
