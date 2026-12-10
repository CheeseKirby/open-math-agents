import Mathlib

namespace Erdos1052Amplification

theorem plus_receipt_from_fermat (q p e : ℕ) (hq : q.Prime) (hqo : Odd q)
    (hp : 1 < p) (he : e ≠ 0) (hrec : q∣p^e+1) :
    padicValNat q (p^e+1) = padicValNat q (p^(q-1)-1) + padicValNat q e := by
  let : Fact q.Prime := ⟨hq⟩
  have hqgt : 2<q := by
    have hone := hq.two_le
    rcases hqo with ⟨k, hk⟩
    omega
  have hq1 : q-1≠0 := by omega
  have hq1nd : ¬q∣q-1 := fun h => by have := Nat.le_of_dvd (by omega : 0<q-1) h; omega
  have hq2nd : ¬q∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have hpnd : ¬q∣p := by
    intro h
    have hd : q∣p^e := dvd_pow h he
    exact hq.not_dvd_one (by simpa using Nat.dvd_sub hrec hd)
  have hpx : (p : ZMod q) ≠ 0 := fun h => hpnd ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hpn (k : ℕ) : ¬q∣p^k := fun h => hpnd (hq.dvd_of_dvd_pow h)
  have hpgt (k : ℕ) (hk : k≠0) : 1 < p^k := one_lt_pow₀ hp hk
  have ha : 1 < p^e := hpgt _ he
  have hFZ := ZMod.pow_card_sub_one_eq_one hpx
  have hF : q∣p^(q-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (hpgt _ hq1).le, Nat.cast_pow, Nat.cast_one, hFZ, sub_self]
  have hsub : padicValNat q (p^e-1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have ht : q∣2 := by
      have h := Nat.dvd_sub hrec hd
      have ha' : p^e+1-(p^e-1)=2 := by omega
      rwa [ha'] at h
    exact hq2nd ht
  have hsq : p^(2*e)-1=(p^e-1)*(p^e+1) := by
    rw [Nat.mul_comm 2 e,pow_mul]
    simpa [mul_comm] using (Nat.pow_two_sub_pow_two (p^e) 1)
  have hvalSq : padicValNat q (p^(2*e)-1)=padicValNat q (p^e+1) := by
    rw [hsq,padicValNat.mul (by omega : p^e-1 ≠ 0) (Nat.succ_ne_zero _),hsub,zero_add]
  have hD : q∣p^(2*e)-1 := by rw [hsq]; exact dvd_mul_of_dvd_right hrec _
  have hpos2e : 2*e≠0 := mul_ne_zero (by decide) he
  have hA := padicValNat.pow_sub_pow hqo (y:=1) (hpgt _ hpos2e) hD (hpn _) hq1
  have hB := padicValNat.pow_sub_pow hqo (y:=1) (hpgt _ hq1) hF (hpn _) hpos2e
  rw [one_pow,hvalSq,padicValNat.eq_zero_of_not_dvd hq1nd,add_zero] at hA
  rw [one_pow,padicValNat.mul (by decide : (2:ℕ)≠0) he,
      padicValNat.eq_zero_of_not_dvd hq2nd,zero_add] at hB
  have hsame : (p^(2*e))^(q-1)-1 = (p^(q-1))^(2*e)-1 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2*e)]
  rw [hsame,hB] at hA
  exact hA.symm

def birth (q : ℕ) (r : ℕ×ℕ) : ℕ :=
  if q ∣ r.1^r.2+1 then padicValNat q (r.1^(q-1)-1) else 0

def amp (q : ℕ) (r : ℕ×ℕ) : ℕ :=
  if q ∣ r.1^r.2+1 then padicValNat q r.2 else 0

theorem row_receipt_decomposition (q : ℕ) (r : ℕ×ℕ) (hq : q.Prime) (hqo : Odd q)
    (hr1 : 1<r.1) (hr2 : r.2≠0) :
    padicValNat q (r.1^r.2+1) = birth q r + amp q r := by
  by_cases hr : q∣r.1^r.2+1
  · simpa [birth,amp,hr] using plus_receipt_from_fermat q r.1 r.2 hq hqo hr1 hr2 hr
  · simp [birth,amp,hr,padicValNat.eq_zero_of_not_dvd hr]

theorem amplification_le_exponent_product (q : ℕ) (rows : List (ℕ×ℕ))
    (hq : q.Prime) (hpos : ∀ r∈rows, r.2≠0) :
    (rows.map (amp q)).sum ≤ padicValNat q (rows.map Prod.snd).prod := by
  let : Fact q.Prime := ⟨hq⟩
  induction rows with
  | nil => simp
  | cons r tail ih =>
    have ht : ∀ t∈tail, (t : ℕ×ℕ).2≠0 := fun t ht => hpos t (by simp [ht])
    have hr : r.2≠0 := hpos r (by simp)
    have htail : (tail.map Prod.snd).prod ≠ 0 := by
      intro hz
      obtain ⟨s,hs,he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
      exact ht s hs he
    rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,padicValNat.mul hr htail]
    have h₁ : amp q r ≤ padicValNat q r.2 := by unfold amp; split <;> simp
    exact Nat.add_le_add h₁ (ih ht)

theorem binary_four_dvd_exponent_prime_mod_eight (a q : ℕ) (ha : 4∣a)
    (hq : q.Prime) (hqo : Odd q) (h : q∣2^a+1) : q % 8=1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,hk⟩ := ha
  let x : ZMod q := 2^k
  have hqgt : 2<q := by
    have hh := hq.two_le
    obtain ⟨i,hi⟩ := hqo
    omega
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hh
    have hq2 : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp hh
    have := Nat.le_of_dvd (by decide : 0<2) hq2
    omega
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro hh
    apply htwo
    linear_combination -hh
  have hz : (2 : ZMod q)^a+1=0 := by
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using hcast
  have hx : x^4 = -1 := by
    rw [hk,Nat.mul_comm 4 k,pow_mul] at hz
    change x^4+1=0 at hz
    linear_combination hz
  have hx0 : x ≠ 0 := pow_ne_zero _ htwo
  have h8 : orderOf x ∣ 8 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [show 8=4*2 by decide,pow_mul,hx]
    norm_num
  have h4 : ¬ orderOf x ∣ 4 := fun hh => hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hh))
  have he : orderOf x=8 := by
    have hle := Nat.le_of_dvd (by decide : 0<8) h8
    generalize heq : orderOf x = d at hle h8 h4 ⊢
    interval_cases d <;> norm_num at *
  have hdiv : orderOf x ∣ q-1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  rw [he] at hdiv
  omega

theorem binary_nonwieferich_receipt (a q : ℕ) (ha : a≠0) (hq : q.Prime) (hqo : Odd q)
    (h : q∣2^a+1) (hW : padicValNat q (2^(q-1)-1)=1) :
    padicValNat q (2^a+1)=1+padicValNat q a := by
  rw [plus_receipt_from_fermat q 2 a hq hqo (by decide) ha h,hW]

theorem amplification_product_dvd (Q : Finset ℕ) (rows : List (ℕ×ℕ))
    (hQ : ∀ p∈Q, p.Prime) (hpos : ∀ r∈rows, r.2≠0) :
    (∏ q ∈ Q, q ^ (rows.map (amp q)).sum) ∣ (rows.map Prod.snd).prod := by
  classical
  have hR : (rows.map Prod.snd).prod ≠ 0 := by
    intro hz
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
    exact hpos r hr he
  have hL : (∏ q ∈ Q, q ^ (rows.map (amp q)).sum) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun q hq => pow_ne_zero _ (hQ q hq).ne_zero
  apply (Nat.factorization_le_iff_dvd hL hR).mp
  intro p
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hQ q hq).ne_zero)]
  have hz (q : ℕ) (hq : q∈Q) (hne : q≠p) :
      (q ^ (rows.map (amp q)).sum).factorization p = 0 := by
    rw [(hQ q hq).factorization_pow,Finsupp.single_eq_of_ne hne.symm]
  by_cases hp : p∈Q
  · rw [Finset.sum_eq_single p (fun q hq hne => hz q hq hne) (fun h => (h hp).elim),
        Nat.factorization_pow_self (hQ p hp),Nat.factorization_def _ (hQ p hp)]
    exact amplification_le_exponent_product p rows (hQ p hp) hpos
  · rw [Finset.sum_eq_zero (fun q hq => hz q hq (fun h => hp (h ▸ hq)))]
    exact Nat.zero_le _

private theorem receipt_product (q : ℕ) [Fact q.Prime] (rows : List (ℕ×ℕ)) :
    padicValNat q (rows.map (fun r => r.1^r.2+1)).prod =
      (rows.map (fun r => padicValNat q (r.1^r.2+1))).sum := by
  induction rows with
  | nil => simp
  | cons r tail ih =>
    have htail : (tail.map (fun r => r.1^r.2+1)).prod ≠ 0 := by
      intro h
      obtain ⟨s,hs,h0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h)
      omega
    rw [List.map_cons,List.prod_cons,padicValNat.mul (Nat.succ_ne_zero _) htail,
      List.map_cons,List.sum_cons,ih]

theorem odd_receipt_balance (q N : ℕ) (rows : List (ℕ×ℕ)) (hq : q.Prime) (hqo : Odd q)
    (hN : N ≠ 0) (hr : ∀ r∈rows, 1<r.1 ∧ r.2≠0)
    (hrel : (rows.map (fun r => r.1^r.2+1)).prod = 2*N) :
    padicValNat q N = (rows.map (birth q)).sum + (rows.map (amp q)).sum := by
  let : Fact q.Prime := ⟨hq⟩
  have hqgt : 2<q := by
    have hh := hq.two_le
    obtain ⟨i,hi⟩ := hqo
    omega
  have hq2nd : ¬q∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have hP := receipt_product q rows
  rw [hrel,padicValNat.mul (by decide : (2:ℕ)≠0) hN,
    padicValNat.eq_zero_of_not_dvd hq2nd,zero_add] at hP
  rw [hP]
  clear hP hrel
  induction rows with
  | nil => simp
  | cons r tail ih =>
    have hz := hr r (by simp)
    have hi := ih (fun t ht => hr t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons]
    rw [row_receipt_decomposition q r hq hqo hz.1 hz.2,hi]
    omega

private theorem prime_powers_product_factorization (Q : Finset ℕ) (f : ℕ → ℕ)
    (hQ : ∀ q∈Q, q.Prime) (p : ℕ) :
    (∏ q∈Q, q ^ f q).factorization p = if p∈Q then f p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hQ q hq).ne_zero)]
  have hz (q : ℕ) (hq : q∈Q) (hne : q≠p) :
      (q^f q).factorization p=0 := by
    rw [(hQ q hq).factorization_pow,Finsupp.single_eq_of_ne hne.symm]
  by_cases hp : p∈Q
  · rw [if_pos hp,Finset.sum_eq_single p (fun q hq hne => hz q hq hne) (fun h => (h hp).elim),
      Nat.factorization_pow_self (hQ p hp)]
  · rw [if_neg hp,Finset.sum_eq_zero (fun q hq => hz q hq (fun h => hp (h ▸ hq)))]

theorem odd_seed_smooth_part_dvd_const_times_index (a : ℕ) (ha : a≠0)
    (Q : Finset ℕ) (hQ : ∀ q∈Q, q.Prime ∧ Odd q) :
    (∏ q∈Q, q^(padicValNat q (2^a+1))) ∣
      a*(∏ q∈Q, q^(padicValNat q (2^(q-1)-1))) := by
  classical
  let f (q : ℕ) := padicValNat q (2^(q-1)-1)
  let g (q : ℕ) := padicValNat q (2^a+1)
  change (∏ q∈Q, q^g q) ∣ a*(∏ q∈Q, q^f q)
  have hpr : ∀ q∈Q, q.Prime := fun q hq => (hQ q hq).1
  have hpos (F : ℕ → ℕ) : (∏ q∈Q, q^F q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hpr q hq).ne_zero)
  apply (Nat.factorization_le_iff_dvd (hpos g) (mul_ne_zero ha (hpos f))).mp
  intro q
  rw [Nat.factorization_mul ha (hpos f),Finsupp.add_apply,
    prime_powers_product_factorization Q g hpr q,prime_powers_product_factorization Q f hpr q]
  by_cases hq : q∈Q
  · rw [if_pos hq,if_pos hq,Nat.factorization_def _ (hpr q hq)]
    dsimp [f,g]
    by_cases h : q∣2^a+1
    · rw [plus_receipt_from_fermat q 2 a (hpr q hq) (hQ q hq).2 (by decide) ha h]
      exact le_of_eq (Nat.add_comm _ _)
    · rw [padicValNat.eq_zero_of_not_dvd h]
      exact Nat.zero_le _
  · rw [if_neg hq,if_neg hq]
    exact Nat.zero_le _

theorem smooth_binary_seed_upper (a : ℕ) (ha : a≠0)
    (Q : Finset ℕ) (hQ : ∀ q∈Q, q.Prime ∧ Odd q)
    (hs : (∏ q∈Q, q^(padicValNat q (2^a+1)))=2^a+1) :
    2^a+1≤a*(∏ q∈Q, q^(padicValNat q (2^(q-1)-1))) := by
  have hd := odd_seed_smooth_part_dvd_const_times_index a ha Q hQ
  rw [hs] at hd
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero ha)
    (Finset.prod_pos fun q hq => pow_pos (hQ q hq).1.pos _)) hd

private theorem square_le_two_pow_four (n : ℕ) (hn : 4≤n) : n^2≤2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have h₄ : 4*n ≤ n*n := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n h
    rw [pow_succ]
    exact (show (n+1)^2 ≤ n^2*2 by nlinarith).trans (Nat.mul_le_mul_right _ ih)

theorem smooth_binary_seed_explicit_exponent_bound (a : ℕ) (ha : 4≤a)
    (Q : Finset ℕ) (hQ : ∀ q∈Q, q.Prime ∧ Odd q)
    (hs : (∏ q∈Q, q^(padicValNat q (2^a+1)))=2^a+1) :
    a < ∏ q∈Q, q^(padicValNat q (2^(q-1)-1)) := by
  let C := ∏ q∈Q, q^(padicValNat q (2^(q-1)-1))
  have hu : 2^a+1≤a*C := smooth_binary_seed_upper a (by omega) Q hQ hs
  have hh := square_le_two_pow_four a ha
  change a<C
  by_contra! h
  have hmul : a*C≤a*a := Nat.mul_le_mul_left a h
  rw [pow_two] at hh
  omega

#print axioms smooth_binary_seed_explicit_exponent_bound
#print axioms smooth_binary_seed_upper
#print axioms odd_seed_smooth_part_dvd_const_times_index
#print axioms odd_receipt_balance
#print axioms amplification_product_dvd
#print axioms binary_nonwieferich_receipt
#print axioms binary_four_dvd_exponent_prime_mod_eight
#print axioms amplification_le_exponent_product
#print axioms row_receipt_decomposition
#print axioms plus_receipt_from_fermat

end Erdos1052Amplification
