# Higher-prefix subcases

The carry reduction in [PR #245224](https://github.com/lefttosolve2/open-math-agents/pull/245224) has two independently replayable computational subchecks here. Neither is a Lean proof or a test of the full domain.

- `node A292569_endpoints.cjs`: all tests for suffixes in [0, 49,999] or [9,999,950,000, 9,999,999,999]; 1,195,245 tests, no failures. Independent padded-string validation. The generated little-endian index-certificate SHA-256 is `4fe61a748297e789a675648946ebd4ff237f5e480fc6a24da0220fe6c72f8a35`.
- `node A292569_three_digits.cjs`: every width-ten suffix with at most three distinct padded digits. There are 10, 45,990, and 6,717,600 words with respectively 1, 2, and 3 distinct digits. Direct decimal arithmetic rechecks all 103,524,489 applicable tests, no failures. The SHA-256 of the streamed witness-index encoding is `1069d2f88a97a9a442a4bd423b0010a723c497d12925e93b3de21f8ed053cc3f`.

Each command writes its own JSON summary in the script directory. The tests use sufficiently strong local digit coverage conditions; they do not rely on enumerating particular high prefixes.
