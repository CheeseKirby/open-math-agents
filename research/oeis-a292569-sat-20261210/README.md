# Certificate-checked SAT pilot for A292569 H2

This is a restricted H2 theorem, not a full H2 proof or an upstream submission. The fixed low six decimal columns are 962740, the four upper columns each belong to {0,2,4,6,7,9}, and the sole query is pivot 8, tail=false. All 1,296 words have exactly that support; 216 have a padded zero in the highest input column. All witness addends are ten-digit pandigital numbers with nonzero highest digit. The proof uses the official revised definition in [PR #245224](https://github.com/lefttosolve2/open-math-agents/pull/245224), pinned to head 5ef5416e32da30a6d627bee13ddff4e70ab9cf38.

## Proof chain

- SATSemantic and SATStructure build the valuation: input and output one-hot bits, a true single-column carry chain for each addend, and one bit for each digit missing from the remainder. Addends do not share an assumed final carry. Each branch's missing-digit clause uses its own exact final carry and the remainder modulo 10^10.
- SATBind reads the five-addend DIMACS and LRAT. Its theorem exact_input is a kernel-checked definitional equality of the parsed clause sequence (relabeled by the concrete schema) to the typed generator. The LRAT refutation references that same parsed formula. No external unit propagation or parser check is assumed as an axiom.
- SATLink.build_countermodel shows that a legal padded input on which every fixed witness fails would satisfy the typed CNF. SATLink.sat_h2 applies LRAT to rule out this countermodel.
- SATOfficial.official_type ties the official H2 definition to the query predicate. SATOfficial.pilot proves just the above one query, not the entire support class or all pivots.
- SATFour.control_CNF_sat exhibits a true SAT model for the four-addend control on padded 0000962740. The exhaustive independent integer replay gives exactly two panel misses, 0000962740 and 0267962740; neither is an H2 counterexample.

## Reproduction and cost

Run the included script with Lean 4.33.1, compiled Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, and its dependencies on LEAN_PATH. It makes a new temporary workspace and compiles in one serial queue. No SAT solver is needed to check the included CNF/LRAT; the optional arithmetic baseline uses Node. For a fresh panel DIMACS, run the generator from a scratch directory, then use CaDiCaL 2.1.2 with `--lrat --no-binary` if desired. It is normal for CaDiCaL to exit 20 for UNSAT and 10 for SAT.

Five-addend DIMACS has 249 variables / 1,439 clauses / 17,643 bytes; the text LRAT has 2,277 bytes. The original desktop experiment measured the standalone LRAT check at 2.002 s / 531.5 MiB; source/typed-CNF binding at 9.243 s / 1,018.3 MiB; arithmetic valuation and SAT-to-sufficient link at 13.585 s / 1,988.9 MiB; official type bridge at 12.643 s / 1,955.9 MiB; four-witness control at 17.512 s / 1,695.2 MiB. Shared modules add separate build time, and these are separate runs, not an aggregate benchmark or a claim of end-to-end speedup over the direct small-panel theorem. Axes checked: only propext, Classical.choice, and Quot.sound. Some command elaboration uses Mathlib's LRAT builder, while the resulting proofs and equality are checked in the standard kernel.

All program inputs are included. The result does not depend on the previously verified enumerative five-addend panel theorem; the certificate with the arithmetic soundness bridge is the proof.
