# A292569: external SAT certificate, 933,120 inputs

[Download the reproducible research ZIP](A292569-permute6-research.zip) (3,496,516 bytes). Its SHA-256 is in [SHA256SUMS](SHA256SUMS).

The scope is one corrected H2 query, pivot 8 and tail=false. The low six padded decimal columns are a permutation of {0,2,4,6,7,9}; the upper four columns independently belong to the same set. The frozen panel contains 233 ten-digit pandigital addends. The SAT encoding tests existence of an input on which none of the fixed addends satisfies the appropriate carry-dependent digit condition.

- **Lean checked:** the exact 933,120-input enumeration and no omission of padded zeros; two small chained, conditional LRAT steps using that original CNF, not the full refutation.
- **Externally checked:** generation of the exact unblocked 3,603-variable, 31,842-clause CNF; the trimmed full positive-RUP proof to the empty clause on those bytes.
- **Not proved here in Lean:** the full CNF refutation and its connection to the entire mathematical slice. This does not prove all H2. No upstream PR accompanies this archive.

The ZIP contains the frozen input and proof, the pinned ordered witness pool, exact numbering semantics, independent checkers, and the Lean sources for the restricted claims. After extracting it, run `bash verify.sh` for the external replay. The separate `bash verify-lean.sh` covers only the two included Lean files.
