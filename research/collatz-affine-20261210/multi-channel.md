# An inverse-chain reduction for the odd-run branch

This is an elementary follow-up observation, not a solution of the entire leaf. Use the reduced Collatz map T, and let n ≡ 5 (mod 9) have j consecutive odd steps up to its first even value x ≡ 2 (mod 4). Write n+1 = 2^j d, so x+1 = 3^j d. The integer d is positive and divisible by 3.

For any odd k between 1 and j, put m_k = 2^(j−k)d−1. This is positive, smaller than n, and is 2 modulo 3. For i ≤ j−k, the shifted iterate from m_k is T^i(m_k)+1 = 3^i 2^(j−k−i)d: all steps with i < j−k are odd since the shifted value is even. Thus the terminal value y_k satisfies x+1 = 3^k(y_k+1). Parity modulo 4 gives y_k ≡ 0 (mod 4), so two even steps give w_k=y_k/4. The two steps from x go through x/2 (odd) and end at (3x+2)/4. Substitution gives the synchronized pair
`w_k, 3^(k+1) w_k + (3^(k+1)−1)/4`.
If that pair merges, the original n and m_k merge.

Writing F(w)=9w+2, this upper endpoint is F^((k+1)/2)(w_k), and w_k=F(w_(k+2)) for consecutive odd channels. Even k yields no new check: its y_k=4w+2, while the preceding channel begins its two steps at y_(k−1)=3y_k+2=12w+8; both reach 3w+2 after two steps. Thus all the checks live on one inverse chain of F, and the integer channel endpoints w_k are 2 modulo 3.

Examples belonging to the original H2's negative-even-pair branch:
- n=2975, j=5, x=22598, k=3: m=371; T^24(n)=T^21(m)=11.
- n=510143, j=6, x=5810858, k=5: m=15941; T^24(n)=T^19(m)=200.

In these examples the first channel does not have a synchronized affine identity by depth 22 in the accompanying replay. This is not a claim that its individual trajectories never meet. The general inverse-chain argument is not part of [the Lean PR](https://github.com/lefttosolve2/open-math-agents/pull/245480) and does not resolve the remaining cases.
