# A292569 finite carry-state/completion certificates

## Scope and exactness

For a fixed actual digit set A, a trie reads the ten padded suffix digits
low-to-high. Its outstanding queries index the allowed pivot/tail pairs in
PR #245224. The stored witness information is the output mask seen so
far and the carry of each candidate addend. Use the required digit mask for
that exact A and query separately for final carry 0 and 1.

For each missing required digit x, the decision witness is that there **does
not exist** a legal completion that reaches that final carry while avoiding
output digit x. A Boolean DP on (remaining addend columns, remaining required
input digits, carry-in, carry-out, forbidden output digit) checks this.
The remaining required input digits are erased when visited. Width never
changes; zero, including an unprinted leading input zero, is treated like
any other allowed column digit. If no completion reaches a final carry, the
avoid test is false for every x, vacuously. This criterion is necessary and
sufficient for one fixed addend to work on every completion of the node.
It is not necessary for availability of some addend that varies with the
completion. Branching preserves completeness of that outer existential.

The checking code weights each covered prefix/query by its exact number of
legal suffix completions. When no witness is certified it branches, and it
checks any uncovered complete word directly; expected full-class counts
are checked. The JS prototype uses exact arithmetic and does not establish
Lean coverage for the displayed complete classes. The separately certified
Lean demonstration instead covers the 243 words with low five digits 89777
and remaining columns in {7,8,9} for all 2,187 applicable H2 cases. It uses
exactly five distinct ten-digit pandigital addends across nine pivot choices.
On the development machine, the demonstration file took 12.96 seconds to
check in Lean with the two shared modules already compiled. This is the
small demonstration's check time, not a run time for a whole digit set or H2.

## Whole-class prototype measurements

| digit set | words | applicable queries | baseline certificate records | avoid-DP records | avoid-DP memo states |
|---|---:|---:|---:|---:|---:|
| {0,8} | 1022 | 18396 | 3422 | 2887 | 1770 |
| {7,8,9} | 55980 | 503820 | 19529 | 15165 | 17750 |
| {5,7,8} | 55980 | 1007640 | 39978 | 22656 | 30062 |
| {0,5,7,8} | 818520 | 14733360 | 680848 | 528980 | 128737 |

The baseline checks that the prefix output mask already covers requirements
for both carry values, or uses the realized carry at a complete word. The
experimental four-symbol panel has 143 entries, selected adaptively while
enumerating the 818,520 words using the published deterministic xorshift
pool; the maximum candidate source index was 193 (zero-based, including
the initial 1023456789 addend at index 0). The CJS file records these fixed
panels for reproduction. These results are not extrapolations to all
larger digit sets. In the four-digit example the 27.9× figure means
14,733,360 applicable queries / 528,980 certificate records; it is not a
speedup. Runtime of the prototype in the same V8 test environment was
13.23 seconds for baseline prefix pruning and 23.25 seconds for avoid-DP.
The difference is consistent with the greater cost per record in this
prototype, even while the record count and trie size are lower.

## Exact high-prefix mask classification (mathematical)

Let p>0. Let k be the number of trailing decimal nines, and let d<9 be
the next digit, taking an implicit leading zero when p consists entirely of
nines. Put q=floor(p/10^(k+1)). Then
p=10^(k+1)q+10^k d+(10^k-1), and p+1=10^(k+1)q+10^k(d+1).
The formulas follow from the decimal carry process and determine q,d,k
uniquely. With Q=D(q), the exact leading digit sets before and after are:
- q>0: Q ∪ {d} ∪ ({9} if k>0), and Q ∪ {d+1} ∪ ({0} if k>0).
- q=0,d>0: {d} ∪ ({9} if k>0), and {d+1} ∪ ({0} if k>0).
- q=0,d=0: k>0 (p>0 excludes k=0), the sets are exactly {9}
  and {1,0}; the implicit pivot zero is not printed before the increment.

Indeed concatenation always preserves the regions following the first
printed digit, even where these regions contain zeros. Only the printed
leading digit needs the q=0,d=0 exception. Given original pandigitality,
the common region Q must cover everything missing from the padded low word
and the printed pivot/nine region. In no carry, q>0 or d>0 makes both
the printed pivot and any trailing nine safe to remove from the low
requirements; in the all-nine exception only 9 can be removed, not d=0.
Thus the original H2 no-carry condition safely remains stronger. In overflow,
an original digit missing from the new high region must have originated
in the low region, printed pivot, or trailing nines, and cannot be d+1 or,
when k>0, zero. This recovers the old sufficient mask; including an
implicit d=0 causes no extra requirement in the exceptional all-nine case
because the new high region actually has zero. No change is proposed to
the submitted reduction in this note.

## Reproduce

The directory contains exactly these four files:

- `A292569AvoidDP.lean`: exact Lean specification and fixed-witness
  soundness/completeness of the Boolean avoidance recurrence.
- `A292569DPDemo.lean`: the exact sufficient H2 test for the 243-word example,
  with actual integer addition, carry splitting, decimal digit masks, and
  `Nat.digits` pandigitality. Both Lean files print their axioms.
- `A292569AvoidBench.cjs`: independent arithmetic prototype with fixed inputs
  for all four whole-class comparisons; run `node A292569AvoidBench.cjs`.
- `README.md`: scope, metrics, and the high-prefix mask classification above.

The demo imports the earlier generic `A292569TwoDigitsGeneric.lean`, available
in `../two-digit-next/` from fork commit
`36b56bf340c94f71c82d034b0a6bd2bef8371379`. In a Lean 4.33.1 environment with
compatible Mathlib libraries on its search path, take a fresh directory
containing the two Lean files and a copy of that generic source, then run:

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --threads=1 -o A292569TwoDigitsGeneric.olean A292569TwoDigitsGeneric.lean || exit
lean --threads=1 -o A292569AvoidDP.olean A292569AvoidDP.lean || exit
lean --threads=1 A292569DPDemo.lean
```

The reported Lean declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The high-prefix classification is a separate mathematical
argument, not a claim that main H2 or the complete arithmetic replay has
been formalized.
