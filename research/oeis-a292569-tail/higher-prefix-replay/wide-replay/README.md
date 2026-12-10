# Wide suffix replay for A292569

All `1,285,956,000` width-ten suffixes containing exactly five distinct decimal digits were checked. They cover `17,360,406,000` sufficient carry/pivot/tail tests in [PR #245224](https://github.com/lefttosolve2/open-math-agents/pull/245224). Every test obtained a valid witness and was rechecked with decimal arithmetic. This is exhaustive for this five-digit-count class only and is not Lean certification.

Reproduction commands in a writable directory:

```sh
node A292569_cover_checkpoint.cjs 5 0 3
g++ -std=c++20 -O3 A292569_cxx_fast.cpp -lcrypto -o a292569_fast
./a292569_fast 5 4 9
python3 collect_h2.py . --format json
```

The two implementations coalesce multiple pivot tests covered by one addend. Both enumerate the domain by decimal digits, search deterministic candidates, and would exhaust all 3,265,920 ten-digit pandigital addends if the candidate pool failed. Verification recomputes the sum digits with direct decimal arithmetic, not the search digit table, and rechecks each covered condition. The digest stream contains 32-bit little-endian pairs (addend lexicographic index, bitset of conditions closed). A digest in the manifest is cumulative within that invocation, not within every independently rerun block. Timing is machine-specific.

Count check: each leading digit has `128,595,600` width-ten suffixes with exactly five distinct digits. For each leading digit other than 9 the block has `1,800,338,400` tests; leading 9 has `1,157,360,400`. The accompanying aggregator verifies each count and avoids double counting duplicate computations of the same block.
