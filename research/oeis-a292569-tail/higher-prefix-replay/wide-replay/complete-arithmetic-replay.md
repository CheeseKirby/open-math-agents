# Complete arithmetic replay of the A292569 carry reduction

## What was checked

[PR #245224](https://github.com/lefttosolve2/open-math-agents/pull/245224) has a Lean-checked sufficient reduction with two parts. This directory supplies an **exhaustive arithmetic replay of the sufficient conditions**, not their end-to-end Lean certification.

- No high prefix: all 3,265,920 pandigital ten-digit inputs had a verified witness, including independent direct checkers.
- High prefix: all 10,000,000,000 width-ten suffixes were enumerated (leading zeroes included). All 121,381,059,609 applicable pivot/tail conditions had a verified witness. The two parts total 121,384,325,529 checked finite cases. No failure was found.

The fact that the higher-prefix domain is exhausted follows both from independent cardinalities of the disjoint digit-count/leading-digit blocks and from the underlying decimal generators. Each search only accepts a candidate after a separate exact decimal-digit check; a candidate-pool heuristic changes the order of testing addends, not the validation predicate. None of the successful final blocks needed its full-pool fall back.

## Substantial limitation

The large final loop is not a Lean kernel proof, does not add an axiom to Lean, and is not submitted as an upstream proof of H2. Its role is to make an independently replayable finite computation available. The reduction used only the explicitly stated sufficient masks; the catalog's upstream merge status is separate.

## Replaying

Use a clean checkout and run `bash reproduce_all.sh` in this directory. It requires Node.js, Python 3, a C++20 compiler, and the OpenSSL development library. This is a deliberately long replay; each subgroup can also be run independently. Compare exact counts and witness-selection SHA-256 fields in the manifest. Elapsed times are not part of the certificate. Within a multi-leading-digit invocation, the transcript SHA accumulates from the invocation's first digit, so rerunning only a middle digit can legitimately select different witnesses. The two engines and two exact validation styles are described in the earlier files.

For prefixes whose padded suffix includes 9, only one incoming-tail flag is checked per pivot; the merged test covers both cases. This intentional identification is part of the formal reduction, not an empirical assumption.
