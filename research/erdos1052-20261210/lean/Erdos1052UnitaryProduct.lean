import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
namespace Freemath.Erdos1052

/-- A unitary divisor takes either all copies of a prime or none. -/
theorem unitary_exponent_iff {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    d.Coprime (n/d) ↔ ∀ p, d.factorization p = 0 ∨ d.factorization p = n.factorization p := by
  have hd0 : d ≠ 0 := fun h => hn (Nat.zero_dvd.mp (h ▸ hd))
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hq : n/d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn0 hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hle := (Nat.factorization_le_iff_dvd hd0 hn).2 hd
  have hf (p : ℕ) :
      (d.gcd (n/d)).factorization p =
        min (d.factorization p) (n.factorization p - d.factorization p) := by
    rw [Nat.factorization_gcd hd0 hq, Nat.factorization_div hd]
    rfl
  constructor
  · intro h p
    have hh : d.gcd (n/d) = 1 := h
    have hx := hf p
    rw [hh] at hx
    simp only [Nat.factorization_one, Finsupp.zero_apply] at hx
    have h := hle p
    omega
  · intro h
    have hz : (d.gcd (n/d)).factorization = 0 := by
      ext p
      rw [hf, Finsupp.zero_apply]
      rcases h p with hp | hp <;> simp [hp]
    rcases (Nat.factorization_eq_zero_iff' _).mp hz with he | he
    · exact False.elim (hd0 (Nat.gcd_eq_zero_iff.mp he).1)
    · exact he

private def subsetRowProd (n : ℕ) (t : Finset ℕ) : ℕ :=
  ∏ p ∈ t, p^(n.factorization p)

private theorem subsetRowProd_pos (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    0 < subsetRowProd n t := by
  unfold subsetRowProd
  apply Finset.prod_pos
  intro p hp
  exact pow_pos ((Nat.mem_primeFactors.mp (ht hp)).1.pos) _

private theorem subsetRowProd_exponent (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors)
    (p : ℕ) : (subsetRowProd n t).factorization p = if p ∈ t then n.factorization p else 0 := by
  have hprime (r : ℕ) (hr : r ∈ t) : Nat.Prime r := (Nat.mem_primeFactors.mp (ht hr)).1
  unfold subsetRowProd
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hprime r hr).ne_zero)]
  by_cases hp : p ∈ t
  · simp only [if_pos hp]
    rw [Finset.sum_eq_single p]
    · simp [(hprime p hp).factorization_pow]
    · intro r hr hne
      simp [(hprime r hr).factorization_pow, hne]
    · exact fun hh => False.elim (hh hp)
  · simp only [if_neg hp]
    apply Finset.sum_eq_zero
    intro r hr
    have hne : r ≠ p := fun he => hp (he ▸ hr)
    simp [(hprime r hr).factorization_pow, hne]

private theorem subsetRowProd_support (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    (subsetRowProd n t).primeFactors = t := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, subsetRowProd_exponent n t ht p]
  by_cases hp : p ∈ t
  · have h := ht hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h
    simp [hp,h]
  · simp [hp]

/-- Sum over all unitary divisors, including the original number. -/
def allUnitaryDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d.Coprime (n/d))

private theorem unitary_eq_image (n : ℕ) (hn : n ≠ 0) :
    allUnitaryDivisors n = n.primeFactors.powerset.image (subsetRowProd n) := by
  ext d
  simp only [allUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image,
    Finset.mem_powerset]
  constructor
  · intro ⟨⟨hd,_⟩,hc⟩
    have hd0 : d ≠ 0 := fun h => hn (Nat.zero_dvd.mp (h ▸ hd))
    have hle := (Nat.factorization_le_iff_dvd hd0 hn).2 hd
    refine ⟨d.primeFactors, Finsupp.support_mono hle, ?_⟩
    calc
      subsetRowProd n d.primeFactors = ∏ p ∈ d.primeFactors, p^(d.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hh : d.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hp
        rcases (unitary_exponent_iff hn hd).1 hc p with hf | hf
        · exact False.elim (hh hf)
        · rw [hf]
      _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
  · rintro ⟨t, ht, rfl⟩
    have hle : (subsetRowProd n t).factorization ≤ n.factorization := by
      intro p
      rw [subsetRowProd_exponent n t ht p]
      split <;> omega
    have hd := (Nat.factorization_le_iff_dvd (subsetRowProd_pos n t ht).ne' hn).1 hle
    refine ⟨⟨hd,hn⟩, (unitary_exponent_iff hn hd).2 ?_⟩
    intro p
    rw [subsetRowProd_exponent n t ht p]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Prime-power abundancy identity in the exact searches. -/
theorem unitarySum_eq_prod (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ allUnitaryDivisors n, d) = ∏ p ∈ n.primeFactors, (p^(n.factorization p)+1) := by
  rw [unitary_eq_image n hn, Finset.sum_image]
  · exact (Finset.prod_add_one n.primeFactors).symm
  · intro s hs t ht h
    exact (subsetRowProd_support n s (Finset.mem_powerset.mp hs)).symm.trans
      ((congrArg Nat.primeFactors h).trans (subsetRowProd_support n t (Finset.mem_powerset.mp ht)))

/-- The proper-divisor definition in the statement of Erdős 1052. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n/d))

theorem allUnitaryErase (n : ℕ) (hn : 0 < n) :
    (allUnitaryDivisors n).erase n = properUnitaryDivisors n := by
  ext d
  simp only [allUnitaryDivisors, properUnitaryDivisors, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨hne, ⟨hd, _⟩, hc⟩
    have dpos : 0 < d := Nat.pos_of_ne_zero (fun h => hn.ne' (Nat.zero_dvd.mp (h ▸ hd)))
    have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hd) hne
    exact ⟨⟨dpos,hlt⟩,hd,hc⟩
  · rintro ⟨⟨_,h⟩,hd,hc⟩
    exact ⟨h.ne,⟨hd,hn.ne'⟩,hc⟩

theorem unitaryPerfect_product_iff (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ properUnitaryDivisors n, d) = n ↔
    (∏ p ∈ n.primeFactors, (p^(n.factorization p)+1)) = 2*n := by
  rw [← unitarySum_eq_prod n hn.ne']
  have hmem : n ∈ allUnitaryDivisors n := by
    simp [allUnitaryDivisors, Nat.mem_divisors, hn.ne', Nat.div_self hn]
  have hs := Finset.sum_erase_add (allUnitaryDivisors n) (fun d => d) hmem
  rw [allUnitaryErase n hn] at hs
  omega

/-- Each odd prime row spends at least one of the available binary slots. -/
theorem unitaryPerfect_binary_budget (n : ℕ) (hn : 0 < n)
    (hp : (∑ d ∈ properUnitaryDivisors n, d) = n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  let s := n.primeFactors.erase 2
  let f : ℕ → ℕ := fun p => p^(n.factorization p)+1
  have htwo (p : ℕ) (h : p ∈ s) : 2 ∣ f p := by
    have hh : p ≠ 2 ∧ p ∈ n.primeFactors := Finset.mem_erase.mp h
    have ho := (Nat.mem_primeFactors.mp hh.2).1.odd_of_ne_two hh.1
    exact ((ho.pow (n := n.factorization p)).add_odd odd_one).two_dvd
  have hfirst : (2:ℕ)^s.card ∣ ∏ p ∈ s, f p := by
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (s := s) (fun _ => (2:ℕ)) f htwo)
  have hsecond := Finset.prod_dvd_prod_of_subset s n.primeFactors f (Finset.erase_subset _ _)
  have hfull : (∏ p ∈ n.primeFactors, f p) = 2*n := (unitaryPerfect_product_iff n hn).1 hp
  have hdiv := dvd_trans hfirst hsecond
  rw [hfull] at hdiv
  have hres := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 hdiv
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at hres
  exact hres

/-- The seed used in the integer search divides the odd part. -/
theorem unitaryPerfect_seed_dvd_oddPart (a m : ℕ) (ha : 0 < a) (hm : Odd m)
    (hp : (∑ d ∈ properUnitaryDivisors (2^a*m), d) = 2^a*m) :
    2^a+1 ∣ m := by
  let n := (2:ℕ)^a*m
  have hm0 : 0 < m := by
    obtain ⟨j,hj⟩ := hm
    omega
  have hn : 0 < n := mul_pos (by positivity) hm0
  have hmdvd : ¬ (2:ℕ) ∣ m := by
    intro h
    obtain ⟨j,hj⟩ := hm
    omega
  have hmfac : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hmdvd
  have hnfac : n.factorization 2 = a := by
    change ((2:ℕ)^a*m).factorization 2 = a
    rw [Nat.factorization_mul (by positivity) hm0.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, hmfac, add_zero]
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hnfac]
    exact ha.ne'
  have hprod := (unitaryPerfect_product_iff n hn).1 hp
  have hd := Finset.dvd_prod_of_mem (fun (p:ℕ) => p^(n.factorization p)+1) hmem
  rw [hprod, hnfac] at hd
  have hd' : 2^a+1 ∣ (2:ℕ)^(a+1)*m := by
    have hrewrite : (2:ℕ)^(a+1)*m = 2*n := by
      rw [pow_succ]
      dsimp [n]
      ring
    rw [hrewrite]
    exact hd
  have hodd : Odd ((2:ℕ)^a+1) :=
    (even_iff_two_dvd.mpr (by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [pow_succ, mul_comm]
      exact dvd_mul_right _ _)).add_odd odd_one
  have hc := (Nat.coprime_pow_right_iff (by omega : 0 < a+1) ((2:ℕ)^a+1) 2).2
    (Nat.coprime_two_right.mpr hodd)
  exact hc.dvd_of_dvd_mul_left hd'

/-- Parity reduction from the original proper-unitary-divisor equation. -/
theorem unitaryPerfect_even (n : ℕ) (hn : 0 < n)
    (hp : (∑ d ∈ properUnitaryDivisors n, d) = n) : Even n := by
  by_contra hne
  have hdvd : ¬ (2:ℕ) ∣ n := fun h => hne (even_iff_two_dvd.mpr h)
  have hnf := Nat.factorization_eq_zero_of_not_dvd hdvd
  have hmem : (2:ℕ) ∉ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hnf]
    simp
  have hc := unitaryPerfect_binary_budget n hn hp
  rw [Finset.erase_eq_of_notMem hmem, hnf, zero_add] at hc
  have hprod := (unitaryPerfect_product_iff n hn).1 hp
  have hprod' := Nat.prod_primeFactors_pow_factorization hn.ne'
  rcases n.primeFactors.eq_empty_or_nonempty with hs | ⟨p,hp'⟩
  · rw [hs, Finset.prod_empty] at hprod
    omega
  · have hpinfo := Nat.mem_primeFactors.mp hp'
    have hn2 : 2 ≤ n := hpinfo.1.two_le.trans (Nat.le_of_dvd hn hpinfo.2.1)
    have hps : n.primeFactors = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨fun hq => Finset.card_le_one_iff.mp hc hq hp', fun he => he.symm ▸ hp'⟩
    rw [hps, Finset.prod_singleton] at hprod hprod'
    omega

/-- Each prime-power component times its successor divides 2N. -/
theorem unitaryComponent_mul_succ_dvd (n p : ℕ) (hn : 0 < n)
    (hh : (∑ d ∈ properUnitaryDivisors n, d) = n) (hp : p ∈ n.primeFactors) :
    p^(n.factorization p)*(p^(n.factorization p)+1) ∣ 2*n := by
  let u := p^(n.factorization p)
  have h₁ : u ∣ n := Nat.ordProj_dvd n p
  have h₂ := Finset.dvd_prod_of_mem (fun (q:ℕ) => q^(n.factorization q)+1) hp
  rw [(unitaryPerfect_product_iff n hn).1 hh] at h₂
  have hc : u.Coprime (u+1) := Nat.coprime_self_add_right.mpr (by simp)
  exact hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h₁ 2) h₂

/-- Arithmetic lower bound behind the large-seed exponent split. -/
theorem oddPart_component_bound (n a p e b m : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hprod : 2^b*m = p^e+1) (hbase : 2^a*p^e ∣ n) (hm : m ∣ n)
    (hcop : Nat.Coprime (2^a*p^e) m) : 2^a*p^(2*e) < 2^b*n := by
  have hdiv := hcop.mul_dvd_of_dvd_of_dvd hbase hm
  have hmul := Nat.mul_le_mul_left (2^b) (Nat.le_of_dvd hn hdiv)
  have hs : 2^a*p^(2*e) < 2^a*p^e*(p^e+1) := by
    rw [two_mul, pow_add]
    have hz : 0 < (2:ℕ)^a*p^e := by positivity
    calc
      _ = 2^a*p^e*p^e := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hz
  calc
    2^a*p^(2*e) < 2^a*p^e*(p^e+1) := hs
    _ = 2^b*((2^a*p^e)*m) := by rw [← hprod]; ring
    _ ≤ 2^b*n := hmul

#print axioms unitaryComponent_mul_succ_dvd
#print axioms oddPart_component_bound
#print axioms unitaryPerfect_product_iff
#print axioms unitaryPerfect_binary_budget
#print axioms unitaryPerfect_seed_dvd_oddPart
#print axioms unitaryPerfect_even

end Freemath.Erdos1052
