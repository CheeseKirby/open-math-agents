import A292569SharpSubmission

/-! With the sharp H1 bound, the finite search for A292569 can stop at 21 digits.
The block lifting argument below is adapted from the merged R1 reduction. -/
namespace OMA.R_oeis_a292569_R1
open OMA.S_oeis_a292569

theorem root_of_21_digits
    (hfinite : ∀ N : ℕ, N < 10^21 → Pandigital N →
      ∃ M : ℕ, M < 10^10 ∧ Pandigital M ∧ Pandigital (N+M)) :
    type_of% @OMA.S_oeis_a292569.main := by
  intro N hN
  let p := N / 10^10
  let r := N % 10^10
  have hr : r < 10^10 := Nat.mod_lt _ (by decide)
  have hn : N = r+10^10*p := by dsimp [r,p]; omega
  obtain ⟨q,hq,hz,hm,hs⟩ := OMA.decimalPair_eleven p
  let n := r+10^10*q
  have hsmall : n < 10^21 := by dsimp [n]; omega
  have hpand : Pandigital n := by
    intro d hd
    exact (append_block 10 hz hm r hr d).mpr (hn ▸ hN d hd)
  obtain ⟨M, hM, hPM, hsum⟩ := hfinite n hsmall hpand
  refine ⟨M, hM, hPM, ?_⟩
  intro d hd
  have hmem := hsum d hd
  by_cases hcarry : r+M < 10^10
  · have hsmallSum : n+M = (r+M)+10^10*q := by dsimp [n]; omega
    have hbigSum : N+M = (r+M)+10^10*p := by omega
    rw [hsmallSum] at hmem
    rw [hbigSum]
    exact (append_block 10 hz hm (r+M) hcarry d).mp hmem
  · let s := r+M-10^10
    have hrem : s < 10^10 := by dsimp [s]; omega
    have hsmallSum : n+M = s+10^10*(q+1) := by dsimp [s,n]; omega
    have hbigSum : N+M = s+10^10*(p+1) := by dsimp [s]; omega
    rw [hsmallSum] at hmem
    rw [hbigSum]
    exact (append_block 10 (by simp) hs s hrem d).mp hmem

end OMA.R_oeis_a292569_R1
#print axioms OMA.R_oeis_a292569_R1.root_of_21_digits
