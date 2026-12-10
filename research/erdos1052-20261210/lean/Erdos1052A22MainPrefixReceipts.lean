import Mathlib.Data.ZMod.Basic
import Erdos1052UnitaryProduct

namespace Freemath.Erdos1052

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

private theorem residue_power {R : Type*} [Monoid R]
    (x : R) (a m : ℕ) (h : x^m=1) : x^a=x^(a%m) := by
  conv_lhs => rw [← Nat.mod_add_div a m,pow_add,pow_mul,h,one_pow,mul_one]

private theorem quarter_of_saturated {m e : ℕ} (x : ZMod m) (y : ZMod 5)
    (hx : x = -1) (hx' : x^e ≠ -1) (hy : y^2 = -1)
    (hy' : y^e ≠ -1) : ∃ k, e=4*k := by
  subst x
  have hx4 := residue_power (-1:ZMod m) e 4 (by ring)
  have hy4 := residue_power y e 4 (by rw [show (4:ℕ)=2*2 by decide,pow_mul,hy]; ring)
  rw [hx4] at hx'
  rw [hy4] at hy'
  have hr := Nat.mod_lt e (by decide : 0<4)
  have hz : e%4=0 := by
    interval_cases he : e%4
    · rfl
    · exact (hx' (by ring)).elim
    · exact (hy' hy).elim
    · exact (hx' (by ring)).elim
  exact ⟨e/4,by omega⟩

private theorem odd_cyclic_obstruction {m e d : ℕ} (x : ZMod m)
    (hx : x^d=1) (hn : (-1:ZMod m)^d≠1) :
    x^e ≠ -1 := by
  intro h
  have hh : (x^e)^d=1 := by rw [← pow_mul,mul_comm e d,pow_mul,hx,one_pow]
  rw [h] at hh
  exact hn hh

private theorem exceptional397_1453 {e : ℕ} (h5 : (397:ZMod 5)^e ≠ -1) :
    (397:ZMod 1453)^e ≠ -1 := by
  intro h
  let u := (397:ZMod 1453)^363
  have hu : u^e=(-1:ZMod 1453) := by
    calc
      _ = ((397:ZMod 1453)^e)^363 := by dsimp [u]; rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ = _ := by rw [h]; decide
  rw [residue_power u e 4 (by decide)] at hu
  have hr := Nat.mod_lt e (by decide : 0<4)
  interval_cases he : e%4
  · exact (by decide : u^0≠-1) hu
  · exact (by decide : u^1≠-1) hu
  · rw [residue_power (397:ZMod 5) e 4 (by decide),he] at h5
    exact h5 (by decide)
  · exact (by decide : u^3≠-1) hu

/-- For the four mandatory bases after the a=22 prefix 3,5,7,13,67,1453,
once 3,5,7 are saturated, neither unpaid ordinary prime can be received. -/
theorem main_prefix_a22_mandatory_cannot_pay {p e : ℕ}
    (hp : p=17 ∨ p=397 ∨ p=727 ∨ p=2113)
    (h3 : (p:ZMod 3)^e ≠ -1) (h5 : (p:ZMod 5)^e ≠ -1)
    (h7 : (p:ZMod 7)^e ≠ -1) :
    (p:ZMod 67)^e ≠ -1 ∧ (p:ZMod 1453)^e ≠ -1 := by
  rcases hp with rfl|rfl|rfl|rfl
  · obtain ⟨k,hk⟩ := quarter_of_saturated (17:ZMod 3) (17:ZMod 5)
      (by decide) h3 (by decide) h5
    rw [hk,pow_mul,pow_mul]
    exact ⟨odd_cyclic_obstruction (d:=33) _ (by decide) (by decide),
      odd_cyclic_obstruction (d:=363) _ (by decide) (by decide)⟩
  · exact ⟨odd_cyclic_obstruction (d:=11) _ (by decide) (by decide),
      exceptional397_1453 h5⟩
  · obtain ⟨k,hk⟩ := quarter_of_saturated (727:ZMod 7) (727:ZMod 5)
      (by decide) h7 (by decide) h5
    rw [hk,pow_mul,pow_mul]
    exact ⟨odd_cyclic_obstruction (d:=33) _ (by decide) (by decide),
      odd_cyclic_obstruction (d:=363) _ (by decide) (by decide)⟩
  · obtain ⟨k,hk⟩ := quarter_of_saturated (2113:ZMod 7) (2113:ZMod 5)
      (by decide) h7 (by decide) h5
    rw [hk,pow_mul,pow_mul]
    exact ⟨odd_cyclic_obstruction (d:=33) _ (by decide) (by decide),
      odd_cyclic_obstruction (d:=11) _ (by decide) (by decide)⟩

#print axioms main_prefix_a22_mandatory_cannot_pay
open scoped BigOperators

private theorem a22_no_duplicate_receipt {n q p w : ℕ}
    (hn : 0<n) (hP : (∑ d ∈ properUnitaryDivisors n,d)=n)
    (hq : q.Prime) (hq3 : 3≤q) (hqe : n.factorization q=1)
    (hp : p∈n.primeFactors) (hw : w∈n.primeFactors) (hnw : p≠w)
    (hpay : q∣w^(n.factorization w)+1) : ¬ q∣p^(n.factorization p)+1 := by
  intro hd
  let g (i : ℕ) := i^(n.factorization i)+1
  have hpow : q^2∣2*n := by
    have hP1 : q∣∏ i ∈ n.primeFactors.erase w,g i :=
      hd.trans (Finset.dvd_prod_of_mem g (Finset.mem_erase.mpr ⟨hnw,hp⟩))
    have hh := Nat.mul_dvd_mul hP1 hpay
    rw [Finset.prod_erase_mul _ _ hw,(unitaryPerfect_product_iff n hn).mp hP] at hh
    simpa [pow_two] using hh
  have hu : ¬ q∣(2:ℕ) := fun h => by
    have ht := Nat.le_of_dvd (by decide : 0<(2:ℕ)) h
    omega
  have htwo : (2:ℕ).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd hu
  have hc := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero)
    (Nat.mul_ne_zero (by decide : (2:ℕ)≠0) hn.ne')).2 hpow q
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.ne',
    Finsupp.add_apply,htwo,hqe,zero_add,Nat.factorization_pow_self hq] at hc
  omega

private theorem a22_prime_dvd_piece {s : Finset ℕ} {g : ℕ → ℕ} {q : ℕ}
    (hq : q.Prime) (hd : q∣∏ p ∈ s,g p) :
    ∃ p∈s,q∣g p := by
  induction s using Finset.induction_on with
  | empty =>
    have h : q∣1 := by simpa using hd
    exact (hq.not_dvd_one h).elim
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact ⟨p,Finset.mem_insert_self _ _,h⟩
    · obtain ⟨r,hr,hd⟩ := ih h
      exact ⟨r,Finset.mem_insert_of_mem hr,hd⟩

/-- In the a=22 prefix with six specified simple rows, neither one of
the four already forced later bases can pay 67 or 1453: each receipt
must be supplied by a prime outside all ten named rows. -/
theorem unitaryPerfect_a22_main_requires_other_payers {n q : ℕ}
    (hn : 0<n) (hP : (∑ d ∈ properUnitaryDivisors n,d)=n)
    (ha : n.factorization 2=22)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1) (h7 : n.factorization 7=1)
    (h13 : n.factorization 13=1) (h67 : n.factorization 67=1)
    (h1453 : n.factorization 1453=1) (hq : q=67 ∨ q=1453) :
    ∃ p∈n.primeFactors, p ∉ ({2,3,5,7,13,67,1453,17,397,727,2113}:Finset ℕ) ∧
      q∣p^(n.factorization p)+1 := by
  have hpq : q.Prime := by rcases hq with rfl|rfl <;> decide
  have hqN : q∣n := by
    rcases hq with rfl|rfl
    · simpa [h67] using Nat.ordProj_dvd n 67
    · simpa [h1453] using Nat.ordProj_dvd n 1453
  have hm {r : ℕ} (hr : r.Prime) (he : n.factorization r=1) : r∈n.primeFactors := by
    have hd : r∣n := by simpa [he] using Nat.ordProj_dvd n r
    exact Nat.mem_primeFactors.mpr ⟨hr,hd,hn.ne'⟩
  have h2m : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(unitaryPerfect_even n hn hP).two_dvd,hn.ne'⟩
  let g (i : ℕ) := i^(n.factorization i)+1
  have hqP : q∣∏ p ∈ n.primeFactors,g p := by
    rw [show (∏ p ∈ n.primeFactors,g p)=2*n from (unitaryPerfect_product_iff n hn).1 hP]
    exact dvd_mul_of_dvd_right hqN 2
  obtain ⟨p,hp,hpay⟩ := a22_prime_dvd_piece hpq hqP
  change q∣p^(n.factorization p)+1 at hpay
  refine ⟨p,hp,?_,hpay⟩
  intro hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with e2|e3|e5|e7|e13|e67|e1453|e17|e397|e727|e2113
  all_goals try
    first
    | subst p; rw [ha] at hpay; rcases hq with rfl|rfl <;> norm_num at hpay
    | subst p; rw [h3] at hpay; rcases hq with rfl|rfl <;> norm_num at hpay
    | subst p; rw [h5] at hpay; rcases hq with rfl|rfl <;> norm_num at hpay
    | subst p; rw [h7] at hpay; rcases hq with rfl|rfl <;> norm_num at hpay
    | subst p; rw [h13] at hpay; rcases hq with rfl|rfl <;> norm_num at hpay
    | subst p; rw [h67] at hpay; rcases hq with rfl|rfl <;> norm_num at hpay
    | subst p; rw [h1453] at hpay; rcases hq with rfl|rfl <;> norm_num at hpay
  all_goals
    have hpm : p=17 ∨ p=397 ∨ p=727 ∨ p=2113 := by omega
    have hnot3 : ¬ 3∣p^(n.factorization p)+1 :=
      a22_no_duplicate_receipt hn hP (by decide) (by decide) h3 hp (hm (by decide) h5)
        (by omega) (by rw [h5]; decide)
    have hnot5 : ¬ 5∣p^(n.factorization p)+1 :=
      a22_no_duplicate_receipt hn hP (by decide) (by decide) h5 hp h2m
        (by omega) (by rw [ha]; decide)
    have hnot7 : ¬ 7∣p^(n.factorization p)+1 :=
      a22_no_duplicate_receipt hn hP (by decide) (by decide) h7 hp (hm (by decide) h13)
        (by omega) (by rw [h13]; decide)
    have forbid {r : ℕ} (h : ¬ r∣p^(n.factorization p)+1) :
        (p:ZMod r)^(n.factorization p) ≠ -1 := by
      intro h'
      apply h
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      push_cast
      rw [h']
      ring
    have hh := main_prefix_a22_mandatory_cannot_pay hpm (forbid hnot3) (forbid hnot5) (forbid hnot7)
    have hh' : (p:ZMod q)^(n.factorization p)=-1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hpay
      push_cast at hz
      linear_combination hz
    rcases hq with rfl|rfl
    · exact hh.1 hh'
    · exact hh.2 hh'

#print axioms unitaryPerfect_a22_main_requires_other_payers

end Freemath.Erdos1052

