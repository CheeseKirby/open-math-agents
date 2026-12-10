import Mathlib
open scoped BigOperators
namespace DecimalColumnReplay
def value (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => value x n + 10^n * x n

def rule (a b s c : ℕ → ℕ) (i : ℕ) : Prop :=
  a i + b i + c i = s i + 10 * c (i+1)

theorem real_addition (a b s c : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, rule a b s c i) :
    value a n + value b n + c 0 = value s n + 10^n*c n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have hPrev := ih fun i hi => h i (by omega)
    have hc := h n (by omega)
    unfold rule at hc
    simp only [value, pow_succ]
    linear_combination hPrev + (10:ℕ)^n * hc

def permute {n : ℕ} (e : Fin n ≃ Fin n) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if hi : i < n then a (e ⟨i,hi⟩) else a i

def digitCount {n : ℕ} (a : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ i : Fin n, if a i = d then 1 else 0

def lowMask {n : ℕ} (a : ℕ → ℕ) (d : ℕ) : Prop := 0 < digitCount (n := n) a d

private theorem permute_at {n : ℕ} (e : Fin n ≃ Fin n) (a : ℕ → ℕ) (i : Fin n) :
    permute e a i = a (e i) := by simp [permute, i.isLt]

theorem permute_count {n : ℕ} (e : Fin n ≃ Fin n) (a : ℕ → ℕ) (d : ℕ) :
    digitCount (n := n) (permute e a) d = digitCount (n := n) a d := by
  simp only [digitCount,permute_at]
  exact Equiv.sum_comp e (fun i : Fin n => if a i = d then (1 : ℕ) else 0)

theorem permute_mask {n : ℕ} (e : Fin n ≃ Fin n) (a : ℕ → ℕ) (d : ℕ) :
    lowMask (n := n) (permute e a) d ↔ lowMask (n := n) a d := by
  simp only [lowMask,permute_count]

theorem permute_digits {n : ℕ} (e : Fin n ≃ Fin n) (a : ℕ → ℕ)
    (h : ∀ i : Fin n, a i < 10) : ∀ i : Fin n, permute e a i < 10 := by
  intro i
  rw [permute_at]
  exact h (e i)

theorem permute_highest {n : ℕ} (e : Fin (n+1) ≃ Fin (n+1)) (a : ℕ → ℕ)
    (h : e (Fin.last n) = Fin.last n) : permute e a n = a n := by
  exact (permute_at e a (Fin.last n)).trans (congrArg (fun i : Fin (n+1) => a i) h)

theorem permute_addition {n : ℕ} (e : Fin n ≃ Fin n) (a b s c : ℕ → ℕ)
    (hc : c 0 = 0)
    (h : ∀ i < n, rule a b s c i)
    (he : ∀ i : Fin n, c i = c (e i) ∧ c (i+1) = c ((e i : Fin n)+1)) :
    value (permute e a) n + value (permute e b) n =
      value (permute e s) n + 10^n*c n := by
  have hr (i : ℕ) (hi : i < n) : rule (permute e a) (permute e b) (permute e s) c i := by
    let j : Fin n := ⟨i,hi⟩
    have old := h (e j) (e j).isLt
    obtain ⟨h1,h2⟩ := he j
    change rule (permute e a) (permute e b) (permute e s) c (j : ℕ)
    unfold rule at *
    simpa only [permute_at, h1, h2] using old
  simpa [hc] using real_addition (permute e a) (permute e b) (permute e s) c n hr

theorem value_upper (a : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, a i < 10) :
    value a n < 10^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have hl := ih fun i hi => h i (by omega)
    have hh := Nat.mul_le_mul_left ((10:ℕ)^n) (show a n ≤ 9 by have := h n (by omega); omega)
    simp only [value,pow_succ]
    omega

theorem permute_width {n : ℕ} (e : Fin (n+1) ≃ Fin (n+1)) (a : ℕ → ℕ)
    (he : e (Fin.last n) = Fin.last n)
    (hd : ∀ i : Fin (n+1), a i < 10) (h0 : 0 < a n) :
    10^n ≤ value (permute e a) (n+1) ∧
      value (permute e a) (n+1) < 10^(n+1) := by
  constructor
  · have hh := Nat.mul_le_mul_left ((10:ℕ)^n)
      (show 1 ≤ permute e a n by rwa [permute_highest e a he])
    simpa only [Nat.mul_one, value] using
      hh.trans (Nat.le_add_left ((10:ℕ)^n * permute e a n) _)
  · apply value_upper
    intro i hi
    exact permute_digits e a hd ⟨i,hi⟩

/-- Equality of bucket cardinalities produces a bijection matching every label,
including repeated labels. No distinctness of digits is needed. -/
noncomputable def matchBuckets {n : ℕ} {β : Type} (input target : Fin n → β)
    (h : ∀ k, Nat.card {i // target i = k} = Nat.card {i // input i = k}) :
    Fin n ≃ Fin n := by
  classical
  let f (k : β) : {i // target i = k} ≃ {i // input i = k} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h k)
  exact (Equiv.sigmaFiberEquiv target).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv input))

theorem matchBuckets_matches {n : ℕ} {β : Type} (input target : Fin n → β)
    (h : ∀ k, Nat.card {i // target i = k} = Nat.card {i // input i = k})
    (i : Fin n) : input (matchBuckets input target h i) = target i := by
  classical
  unfold matchBuckets
  let f : {x // target x = target i} ≃ {x // input x = target i} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h (target i))
  exact (f ⟨i,rfl⟩).property

def label {n : ℕ} (a c : ℕ → ℕ) (i : Fin (n+1)) : ℕ × ℕ × ℕ × Prop :=
  (c i, c (i+1), a i, i = Fin.last n)

theorem matchColumns {n : ℕ} (a target c carry : ℕ → ℕ)
    (h : ∀ k, Nat.card {i // label (n := n) target carry i = k} =
         Nat.card {i // label (n := n) a c i = k}) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), e (Fin.last n) = Fin.last n ∧
      (∀ i : Fin (n+1), carry i = c (e i) ∧ carry (i+1) = c ((e i : Fin (n+1))+1)) ∧
      (∀ i : Fin (n+1), permute e a i = target i) := by
  let e := matchBuckets (label (n := n) a c) (label (n := n) target carry) h
  have he (i : Fin (n+1)) : label a c (e i) = label target carry i :=
    matchBuckets_matches _ _ h i
  have top : e (Fin.last n) = Fin.last n := by
    have ht := congrArg (fun q : ℕ × ℕ × ℕ × Prop => q.2.2.2) (he (Fin.last n))
    exact Eq.mpr ht rfl
  refine ⟨e, top, ?_, ?_⟩
  · intro i
    exact ⟨(congrArg Prod.fst (he i)).symm,
      (congrArg (fun q => q.2.1) (he i)).symm⟩
  · intro i
    rw [permute_at]
    exact congrArg (fun q => q.2.2.1) (he i)

theorem value_congr (a b : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, a i = b i) :
    value a n = value b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value,value,ih (fun i hi => h i (by omega)),h n (by omega)]

/-- The property that every decimal digit occurs, including possible final carry. -/
def coversAll {n : ℕ} (s : ℕ → ℕ) (lastCarry : ℕ) : Prop :=
  ∀ d < 10, lowMask (n := n) s d ∨ (0 < lastCarry ∧ lastCarry = d)

theorem permute_coversAll {n : ℕ} (e : Fin n ≃ Fin n) (s : ℕ → ℕ) (lastCarry : ℕ) :
    coversAll (n := n) (permute e s) lastCarry ↔ coversAll (n := n) s lastCarry := by
  simp only [coversAll,permute_mask]

theorem permute_distinctTen (e : Fin 10 ≃ Fin 10) (a : ℕ → ℕ) :
    (∀ d < 10, digitCount (n := 10) (permute e a) d = 1) ↔
    (∀ d < 10, digitCount (n := 10) a d = 1) := by
  simp only [permute_count]

/-- Unmarked bucket counts suffice if the distinguished labels agree: exchange
the two matching images inside the one bucket containing the pivot. -/
theorem matchBuckets_fix {n : ℕ} {β : Type} (input target : Fin n → β)
    (p : Fin n) (hp : input p = target p)
    (h : ∀ k, Nat.card {i // target i = k} = Nat.card {i // input i = k}) :
    ∃ e : Fin n ≃ Fin n, e p = p ∧ ∀ i : Fin n, input (e i) = target i := by
  classical
  let e := matchBuckets input target h
  have he (i : Fin n) : input (e i) = target i := matchBuckets_matches _ _ h i
  have heq : input (e p) = input p := (he p).trans hp.symm
  refine ⟨e.trans (Equiv.swap (e p) p), ?_, ?_⟩
  · simp
  · intro i
    change input (Equiv.swap (e p) p (e i)) = target i
    rw [show target i = input (e i) from (he i).symm]
    by_cases h1 : e i = e p
    · rw [h1,Equiv.swap_apply_left,heq]
    by_cases h2 : e i = p
    · rw [h2,Equiv.swap_apply_right,heq]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def carryDigitLabel {n : ℕ} (a c : ℕ → ℕ) (i : Fin n) : ℕ × ℕ × ℕ :=
  (c i, c (i+1), a i)

/-- Counts by carry-in, carry-out, and input digit need not mark the highest
column separately when the highest carry/digit label itself agrees. -/
theorem matchColumns_unmarked {n : ℕ} (a target c carry : ℕ → ℕ)
    (htop : carryDigitLabel a c (Fin.last n) = carryDigitLabel target carry (Fin.last n))
    (h : ∀ k, Nat.card {i // carryDigitLabel (n := n+1) target carry i = k} =
         Nat.card {i // carryDigitLabel (n := n+1) a c i = k}) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), e (Fin.last n) = Fin.last n ∧
      (∀ i : Fin (n+1), carry i = c (e i) ∧ carry (i+1) = c ((e i : Fin (n+1))+1)) ∧
      (∀ i : Fin (n+1), permute e a i = target i) := by
  obtain ⟨e, hep, he⟩ := matchBuckets_fix _ _ (Fin.last n) htop h
  refine ⟨e,hep,?_,?_⟩
  · intro i
    exact ⟨(congrArg Prod.fst (he i)).symm,(congrArg (fun q => q.2.1) (he i)).symm⟩
  · intro i
    rw [permute_at]
    exact congrArg (fun q => q.2.2) (he i)

theorem transfer_actual {n : ℕ} (a target b s c carry : ℕ → ℕ)
    (hi : carry 0 = 0)
    (h : ∀ i < n+1, rule a b s c i)
    (hb : ∀ k, Nat.card {i // label (n := n) target carry i = k} =
          Nat.card {i // label (n := n) a c i = k}) :
    ∃ e : Fin (n+1) ≃ Fin (n+1),
      e (Fin.last n) = Fin.last n ∧ carry (n+1) = c (n+1) ∧
      (∀ i : Fin (n+1), permute e a i = target i) ∧
      value target (n+1) + value (permute e b) (n+1) =
        value (permute e s) (n+1) + 10^(n+1)*c (n+1) := by
  obtain ⟨e,ht,hc,ha⟩ := matchColumns a target c carry hb
  have hf : carry (n+1) = c (n+1) := by
    have htop := (hc (Fin.last n)).2
    rwa [ht] at htop
  have hr (i : ℕ) (hi : i < n+1) :
      rule (permute e a) (permute e b) (permute e s) carry i := by
    let j : Fin (n+1) := ⟨i,hi⟩
    obtain ⟨h1,h2⟩ := hc j
    change rule (permute e a) (permute e b) (permute e s) carry (j : ℕ)
    unfold rule
    simpa only [rule,permute_at,h1,h2] using h (e j) (e j).isLt
  refine ⟨e,ht,hf,ha,?_⟩
  have hv : value (permute e a) (n+1) = value target (n+1) :=
    value_congr _ _ _ (fun i hi => ha ⟨i,hi⟩)
  simpa [hi,hf,hv] using real_addition (permute e a) (permute e b) (permute e s) carry (n+1) hr

theorem transfer_actual_unmarked {n : ℕ} (a target b s c carry : ℕ → ℕ)
    (hi : carry 0 = 0)
    (h : ∀ i < n+1, rule a b s c i)
    (htop : carryDigitLabel a c (Fin.last n) = carryDigitLabel target carry (Fin.last n))
    (hb : ∀ k, Nat.card {i // carryDigitLabel (n := n+1) target carry i = k} =
          Nat.card {i // carryDigitLabel (n := n+1) a c i = k}) :
    ∃ e : Fin (n+1) ≃ Fin (n+1),
      e (Fin.last n) = Fin.last n ∧ carry (n+1) = c (n+1) ∧
      (∀ i : Fin (n+1), permute e a i = target i) ∧
      value target (n+1) + value (permute e b) (n+1) =
        value (permute e s) (n+1) + 10^(n+1)*c (n+1) := by
  obtain ⟨e,ht,hc,ha⟩ := matchColumns_unmarked a target c carry htop hb
  have hf : carry (n+1) = c (n+1) := by
    have htop := (hc (Fin.last n)).2
    rwa [ht] at htop
  have hr (i : ℕ) (hi : i < n+1) :
      rule (permute e a) (permute e b) (permute e s) carry i := by
    let j : Fin (n+1) := ⟨i,hi⟩
    obtain ⟨h1,h2⟩ := hc j
    change rule (permute e a) (permute e b) (permute e s) carry (j : ℕ)
    unfold rule
    simpa only [rule,permute_at,h1,h2] using h (e j) (e j).isLt
  refine ⟨e,ht,hf,ha,?_⟩
  have hv : value (permute e a) (n+1) = value target (n+1) :=
    value_congr _ _ _ (fun i hi => ha ⟨i,hi⟩)
  simpa [hi,hf,hv] using real_addition (permute e a) (permute e b) (permute e s) carry (n+1) hr

/-- A decimal addend, represented by ten legal columns with a nonzero highest
digit and occurrences of all ten digits. -/
def pandigitalWord (b : ℕ → ℕ) : Prop :=
  (∀ i : Fin 10, b i < 10) ∧ 0 < b 9 ∧ ∀ d < 10, lowMask (n := 10) b d

/-- The two sufficient mask tests for the same pivot and trailing-nine flag.
A legal carry is zero or one; the zero case corresponds to r+M < 10^10.
The masks represent ten low columns, padded with zeros. -/
def sufficientMask (a s : ℕ → ℕ) (finalCarry pivot : ℕ) (tail : Bool) : Prop :=
  ∀ x < 10, if finalCarry = 0 then
    lowMask (n := 10) a x →
      (lowMask (n := 10) a 9 ∨ x ≠ (if tail then 9 else pivot)) →
      lowMask (n := 10) s x
  else
    (lowMask (n := 10) a x ∨ x = pivot ∨ (tail = true ∧ x = 9)) →
      x ≠ pivot+1 → (tail = true → x ≠ 0) → lowMask (n := 10) s x

theorem transfer_certificate_along (a target b s c : ℕ → ℕ)
    (pivot : ℕ) (tail : Bool) (e : Fin 10 ≃ Fin 10)
    (htop : e (Fin.last 9) = Fin.last 9)
    (hm : ∀ i : Fin 10, permute e a i = target i)
    (hadd : value target 10 + value (permute e b) 10 =
      value (permute e s) 10 + 10^10*c 10)
    (hd : ∀ i : Fin 10, s i < 10) (hc : c 10 ≤ 1)
    (hM : pandigitalWord b) (hok : sufficientMask a s (c 10) pivot tail) :
    ∃ b' s' : ℕ → ℕ,
      pandigitalWord b' ∧
      10^9 ≤ value b' 10 ∧ value b' 10 < 10^10 ∧
      (∀ i : Fin 10, s' i < 10) ∧
      value target 10 + value b' 10 = value s' 10 + 10^10*c 10 ∧
      (value target 10 + value b' 10 < 10^10 ↔ c 10 = 0) ∧
      sufficientMask target s' (c 10) pivot tail := by
  obtain ⟨hlegal, hlead, hall⟩ := hM
  have hw := permute_width (n := 9) e b htop hlegal hlead
  have hlegal' := permute_digits e s hd
  have hsU : value (permute e s) 10 < 10^10 :=
    value_upper _ _ (fun i hi => hlegal' ⟨i,hi⟩)
  have hMask (x : ℕ) : lowMask (n := 10) target x ↔ lowMask (n := 10) a x := by
    have eq : digitCount (n := 10) (permute e a) x = digitCount (n := 10) target x := by
      unfold digitCount
      exact Finset.sum_congr rfl (fun i _ => by rw [hm i])
    rw [lowMask,lowMask, ← eq,permute_count]
  refine ⟨permute e b, permute e s, ?_, hw.1, hw.2, hlegal', hadd, ?_, ?_⟩
  · exact ⟨permute_digits e b hlegal, by rwa [permute_highest e b htop],
      fun d hd' => (permute_mask e b d).2 (hall d hd')⟩
  · rw [hadd]
    rcases (show c 10 = 0 ∨ c 10 = 1 by omega) with h | h <;> simp [h] <;> omega
  · simpa only [sufficientMask, hMask, permute_mask] using hok

/-- Marked version: the same finite pivot/tail certificate replays for the
target word without invoking any finite search. -/
theorem transfer_H2_certificate (a target b s c carry : ℕ → ℕ)
    (pivot : ℕ) (tail : Bool)
    (hi : carry 0 = 0)
    (h : ∀ i < 10, rule a b s c i)
    (hb : ∀ k, Nat.card {i // label (n := 9) target carry i = k} =
          Nat.card {i // label (n := 9) a c i = k})
    (hd : ∀ i : Fin 10, s i < 10) (hc : c 10 ≤ 1)
    (hM : pandigitalWord b) (hok : sufficientMask a s (c 10) pivot tail) :
    ∃ b' s' : ℕ → ℕ,
      pandigitalWord b' ∧
      10^9 ≤ value b' 10 ∧ value b' 10 < 10^10 ∧
      (∀ i : Fin 10, s' i < 10) ∧
      value target 10 + value b' 10 = value s' 10 + 10^10*c 10 ∧
      (value target 10 + value b' 10 < 10^10 ↔ c 10 = 0) ∧
      sufficientMask target s' (c 10) pivot tail := by
  obtain ⟨e,htop,_,hm,hadd⟩ := transfer_actual (n := 9) a target b s c carry hi h hb
  exact transfer_certificate_along a target b s c pivot tail e htop hm hadd hd hc hM hok

/-- Unmarked counts with an explicit equality of the highest column labels. -/
theorem transfer_H2_certificate_unmarked (a target b s c carry : ℕ → ℕ)
    (pivot : ℕ) (tail : Bool)
    (hi : carry 0 = 0)
    (h : ∀ i < 10, rule a b s c i)
    (htop : carryDigitLabel a c (Fin.last 9) = carryDigitLabel target carry (Fin.last 9))
    (hb : ∀ k, Nat.card {i // carryDigitLabel (n := 10) target carry i = k} =
          Nat.card {i // carryDigitLabel (n := 10) a c i = k})
    (hd : ∀ i : Fin 10, s i < 10) (hc : c 10 ≤ 1)
    (hM : pandigitalWord b) (hok : sufficientMask a s (c 10) pivot tail) :
    ∃ b' s' : ℕ → ℕ,
      pandigitalWord b' ∧
      10^9 ≤ value b' 10 ∧ value b' 10 < 10^10 ∧
      (∀ i : Fin 10, s' i < 10) ∧
      value target 10 + value b' 10 = value s' 10 + 10^10*c 10 ∧
      (value target 10 + value b' 10 < 10^10 ↔ c 10 = 0) ∧
      sufficientMask target s' (c 10) pivot tail := by
  obtain ⟨e,he,_,hm,hadd⟩ :=
    transfer_actual_unmarked (n := 9) a target b s c carry hi h htop hb
  exact transfer_certificate_along a target b s c pivot tail e he hm hadd hd hc hM hok

/-
R1.H2.R1.H2 correspondence: lowMask is membership in exactly 10 decimal
columns (including leading zeros); its covered inputs/output lows are r and
(if r+M < B then r+M else r+M-B), with B=10^10. The two branches of
sufficientMask are transcribed from the R1.H2.R1.H2 conditions. Its separate
admissibility guard (tail=false ∨ ¬ seen 10 r 9) is preserved by permute_mask
and pivot<9 is unchanged. The numerical ten-digit addend is value b' 10.
-/
#print axioms transfer_H2_certificate
#print axioms transfer_H2_certificate_unmarked

#print axioms permute_addition
#print axioms permute_count
#print axioms permute_width
#print axioms transfer_actual
#print axioms transfer_actual_unmarked
end DecimalColumnReplay

