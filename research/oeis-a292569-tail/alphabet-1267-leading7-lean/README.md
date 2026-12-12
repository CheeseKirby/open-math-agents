# A292569 H2: leading 7 over {1,2,6,7}

A restricted Lean theorem, not a full H2 solution and not an upstream submission. For all 262,144 ten-place words starting with 7 and using only {1,2,6,7}, this archive verifies every official pivot/tail obligation (4,718,592, counting both tails). Exactly 204,630 words use all four digits.

The certificate tries compact 4-, 5-, and 6-column templates before sending just three remaining suffixes to targeted overflow tests and the seventh-column repair. It never enumerates all input words in the Lean proof. An independent Node replay checks actual ten-place integer addition for every word and obligation.

Pinned Lean 4.33.1 imports the official A292569 H2 reduction merged in PR #245224, Git blob 8785a414a33ce8b3e7ce6ab2cb18d259cc78f389, and the matching built OMA/Mathlib dependencies. Set LEAN_PATH to those dependencies, run bash replay.sh, and run node verify-full-leading7.cjs for independent arithmetic. Final declaration: OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Mixed1267All.mixed1267_all_leading7_h2, standard axioms only.
