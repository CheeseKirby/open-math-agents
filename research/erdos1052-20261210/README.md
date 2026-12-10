# Erdős Problem 1052: verified partial results (2026-12-10)

**Not a solution or disproof.** The open question is whether the set of unitary perfect numbers is finite. We do not have a uniform bound on the 2-adic exponent. These notes are separate from the upstream proofs queue.

Write a = v₂(N), and let m be the number of distinct odd prime factors of N.

| a | m excluded by complete, exact integer replay |
|---|---|
| 20 | 13, 15, 17 |
| 22 | 15, 17, 19 |

The exact replay uses the Lean-proved fact that if both 3 and 5 occur with exponent one then m is even. For a=20 the broad six-row frontiers, after this parity filter, contain 347, 558, and 549 cases. For a=22 they contain 584, 723, and 639 cases. The fixed-a classification is an exact computational result, not a full Lean formalization.

At (a,m)=(22,14), exact integer replay ruled out 1791 of 1792 initial six-row prefixes. The remaining prefix is (3,5,7,13,67,1453); counts 4, 7, 8 of repeated odd primes have been ruled out there, while counts 5 and 6 remain open. The included Lean theorem forces the payers of 67 and 1453 outside both the six initial rows and the four mandatory bases 17,397,727,2113.

For v₃(N)=v₅(N)=1 and even a, the mod-9 and mod-5 phase filters are Lean-verified. For a fixed finite set S of odd primes the S-part of 2^a+1 divides a·C_S where C_S=∏_{q∈S}q^{v_q(2^{q−1}−1)}. This does not control an arbitrary S varying with N.

For odd a, v₃(N)=1, 5∤N, and repeated bases equal to (11,17,19,41,79) or (11,17,19,53,79), the exact integer certificates show that at least one exponent-one odd prime exceeds 10^10. This is a lower bound, not an exclusion of either support.

Lean 4.33.1 checked the standalone structural lemmas with standard axioms only. The attached replay archive, when present, contains exact integer certificates, generation code, and completion logs. Cut or interrupted branches are not counted as proofs.

Problem: https://lefttosolve.com/p/Erdos1052.erdos_1052
