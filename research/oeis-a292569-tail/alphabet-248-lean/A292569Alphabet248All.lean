import A292569Alphabet248Proof
import A292569Alphabet248Leading8

namespace OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Alphabet248
open OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
open OMA.S_oeis_a292569
open Leading8

private theorem column (i k n : Nat) (hi : i < k) :
    pad k n ((n / 10^i) % 10) := by
  induction i generalizing k n with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      exact Or.inl (by simp)
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have w := ih k (n/10) (by omega)
      change (n / 10^(i+1)) % 10 = n % 10 ∨ pad k (n/10) ((n / 10^(i+1)) % 10)
      right
      simpa [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using w

private theorem all_suffix_words (k base n : Nat) (hn : n < 10^k)
    (support : ∀ x < 10, pad k n x → A x) :
    10^k*base+n ∈ suffixes k base := by
  induction k generalizing base n with
  | zero =>
    have ez : n = 0 := by simpa using hn
    simp [suffixes,ez]
  | succ k ih =>
    let d := n / 10^k
    let r := n % 10^k
    have h10 : d < 10 := by
      dsimp [d]
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:Nat)^k)).2
      simpa [pow_succ, Nat.mul_comm] using hn
    have hd : A d := by
      have w := column k (k+1) n (by omega)
      change pad (k+1) n (d % 10) at w
      rw [Nat.mod_eq_of_lt h10] at w
      exact support d h10 w
    have hR : r < 10^k := Nat.mod_lt _ (by positivity)
    have he : r + 10^k*d = n := by
      exact Nat.mod_add_div n (10^k)
    have hr : ∀ x < 10, pad k r x → A x := by
      intro x hx hw
      apply support x hx
      apply pad_extend (by omega : k ≤ k+1)
      rw [← he, pad_add_power]
      exact hw
    have w := ih (10*base+d) r hR hr
    rw [suffixes]
    apply List.mem_flatMap.mpr
    refine ⟨d, ?_, ?_⟩
    · simpa [A] using hd
    · convert w using 1
      calc
        10^(k+1)*base+n = 10^(k+1)*base+(r+10^k*d) := congrArg (fun x => 10^(k+1)*base+x) he.symm
        _ = 10^k*(10*base+d)+r := by rw [pow_succ]; ring

/-- Exact official H2 on every ten-place word over {2,4,8}. No
upper-word enumeration is used. The bound is required by the official H2. -/
theorem alphabet248_h2 (n : Nat) (hn : n < 10^10)
    (support : ∀ x < 10, pad 10 n x → A x) :
    ∀ d < 9, ∀ t : Bool, (t = false ∨ ¬ pad 10 n 9) →
      ∃ m < 10^10, Pandigital m ∧ ∀ x < 10,
        if n+m < 10^10 then
          pad 10 n x → (pad 10 n 9 ∨ x ≠ (if t then 9 else d)) → pad 10 (n+m) x
        else (pad 10 n x ∨ x = d ∨ (t = true ∧ x = 9)) →
          x ≠ d+1 → (t = true → x ≠ 0) → pad 10 (n+m-10^10) x := by
  have hTop : n / 1000000000 < 10 := by norm_num at hn; omega
  have hA (i : Nat) (hi : i < 10) : A ((n/10^i)%10) :=
    support _ (Nat.mod_lt _ (by decide)) (column i 10 n hi)
  have lead : A (n/1000000000) := by
    have w := hA 9 (by decide)
    change A ((n/1000000000)%10) at w
    rwa [Nat.mod_eq_of_lt hTop] at w
  by_cases hLow : n < 8000000000
  · let a := (n/100)%10
    let b := (n/10)%10
    let c := n%10
    let q := n/1000
    have ha : A248 a := hA 2 (by decide)
    have hb : A248 b := hA 1 (by decide)
    have hc : A248 c := show A c from (by simpa [c] using hA 0 (by decide))
    have hq : q < 8000000 := by dsimp [q]; omega
    have e : 100*a+10*b+c+1000*q = n := by dsimp [a,b,c,q]; omega
    have supp : ∀ x < 10, pad 10 n x → A248 x := support
    have w := alphabet248_low_h2 ha hb hc hq (by simpa only [e] using supp)
    simpa only [e] using w
  · let a := n % 100000
    let q := n / 100000
    have hq : 80000 ≤ q := by dsimp [q]; omega
    have hq' : q < 90000 := by
      rcases lead with h | h | h <;> dsimp [q] <;> omega
    have e : a+100000*q = n := by dsimp [a,q]; omega
    have haS : ∀ x < 10, pad 5 a x → A x := by
      intro x hx h
      apply support x hx
      apply pad_extend (by decide : 5 ≤ 10)
      rw [← e, show (100000:Nat) = 10^5 by decide, pad_add_power]
      exact h
    have ha' : a ∈ suffixes 5 0 := by
      simpa using all_suffix_words 5 0 a (Nat.mod_lt _ (by decide)) haS
    have w := alphabet248_high8_h2 a q ha' hq hq' (by simpa only [e] using support)
    simpa only [e] using w

#print axioms alphabet248_h2
end OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Alphabet248
