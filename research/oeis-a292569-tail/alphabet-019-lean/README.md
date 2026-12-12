# A292569 H2: padded alphabet {0,1,9}

Restricted Lean theorem, not the full H2 conjecture and not an upstream submission. This archive proves the official H2 predicate on all 59,049 ten-place padded words whose digits lie in {0,1,9}. This class is disjoint from the previously archived {2,4,8} class. It includes 55,980 words using exactly all three digits. Across allowed pivot/tail choices there are 540,657 conditions.

The leading 0 or 1 branch guarantees no carry beyond the ten-place word and only tests four-column suffixes. The leading 9 branch guarantees a carry and tests five-column suffixes; the Lean proof checks requirements for every official pivot and Boolean tail. The independent decimal replay uses its own witnesses and checks all eligible conditions directly. The code imports the official reduction from merged PR #245224 (Git blob 8785a414a33ce8b3e7ce6ab2cb18d259cc78f389).

## Replay

Use Lean 4.33.1 with official OMA and the matching built Mathlib dependencies in LEAN_PATH. See the adjacent alphabet-248-lean archive for a LEAN_PATH setup example. Use `bash replay.sh` and `node verify-all-three-019-independent.cjs`. The final declaration is `OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.GenericPilot.alphabet019_h2`. It depends only on propext, Classical.choice and Quot.sound. One observed serial run took 42.194 seconds and peaked at approximately 3.87 GB working set.
