# Arithmetic prototypes for formal replay compression

The [Lean transfer lemmas](../) show that a witnessed decimal addition can be moved to a different input with the same digit counts in each incoming/outgoing carry class, with the highest column preserved. These prototypes test two ways to use that lemma. They are not final Lean coverage proofs.

- All 46,000 padded suffixes with at most two distinct digits: 10,185 representative witness rows, covering 745,209 pivot/tail tests. The program independently validates each transferred arithmetic witness.
- All 6,763,600 padded suffixes with at most three distinct digits: 768,091 rows, covering 103,524,489 tests.
- The 1,024 padded suffixes whose digits are in {0,9}: eight fixed pandigital addends suffice for all 9,225 tests. The global witness pool is then cross-checked using a separate string decoder.

Run the corresponding Node.js scripts to regenerate the statistics and row tables. The last case is a useful small target for proving the entire pipeline inside Lean, not just its orbit transfer step.
