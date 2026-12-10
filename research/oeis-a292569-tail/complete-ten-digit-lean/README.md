# OEIS A292569: the complete ten-digit input case

**For every pandigital input below 10,000,000,000 there is a pandigital addend below 10,000,000,000 whose sum with that input is pandigital.** This covers all 3,265,920 qualifying natural numbers. No result for arbitrary input size is claimed here.

[Download the reproducible Lean source archive](./verified-all-ten-digit-v1.zip) · [SHA-256 checksum](./SHA256SUMS)

Archive SHA-256: `32b3045f09a3f0f69e504ff71336392931e1838562f733b57131b216320abb29` (1,861,219 bytes).

This is a **research archive**, not an upstream proof submission. The original nine-branch assembly, its exact ordinary-natural statement and the final axiom audit were accepted by Lean 4.33.1; the only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The archive includes all 751 Lean source files, a compact certificate, generators, dependency pins and instructions for a clean kernel replay. All 741 generated sources were regenerated separately and matched byte for byte. No precompiled proof object is required or included.

After extracting the archive, run the commands in its README. The mathematical entry point is `src/LowTail.lean`; `src/AuditFull.lean` checks the exact theorem type, and `AUDIT.txt` records the checked statement and axioms. The separate high-prefix computation is not used as a substitute for this proof, nor does this proof certify that computation.
