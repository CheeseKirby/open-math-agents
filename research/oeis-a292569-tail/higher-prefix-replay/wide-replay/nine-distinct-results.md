# Exactly nine distinct digits

The wider-prefix branch of the Lean reduction in [PR #245224](https://github.com/lefttosolve2/open-math-agents/pull/245224) has now also been checked for every width-ten suffix with exactly nine distinct digits, including leading zero when present. All 163,296,000 suffixes were enumerated, and all 1,616,630,400 applicable pivot/carry/tail tests had a verified witness. No exhaustive-pool fallback was required. This is an exhaustive computational replay for this class, not Lean certification and not a full proof.

Run the programs in this directory as follows to reproduce the selected checkpoints:
```sh
node A292569_cover_checkpoint.cjs 9 0 5
g++ -std=c++20 -O3 A292569_cxx_fast.cpp -lcrypto -o a292569_fast
./a292569_fast 9 6 9
python3 collect_h2.py . --format json
```
Each leading digit has 16,329,600 words in this class. For leading 0 through 8 there are 163,296,000 tests per leading digit; for leading 9 there are 146,966,400. Digests in the manifest are cumulative within each invocation, not independently randomized. This class is disjoint from the previously documented at-most-five-distinct and all-ten-distinct tests.
