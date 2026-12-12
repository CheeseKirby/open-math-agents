import OMAReductions.R_oeis_a292569_R1_H2_R1

namespace OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
open OMA.S_oeis_a292569

def pad : Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ : Nat => Nat → Nat → Prop)
    (fun _ _ => False) (fun _ ih n x => x = n % 10 ∨ ih (n / 10) x)

theorem pad_add_power (k n q x : Nat) :
    pad k (n + 10^k*q) x ↔ pad k n x := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e : n + 10^(k+1)*q = 10*(10^k*q)+n := by rw [pow_succ]; ring
    change (x = (n + 10^(k+1)*q) % 10 ∨
      pad k ((n + 10^(k+1)*q)/10) x) ↔ (x = n%10 ∨ pad k (n/10) x)
    rw [e, Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < (10:Nat))]
    rw [Nat.add_comm (10^k*q), ih]

theorem pad_extend {k l n x : Nat} (h : k ≤ l) (hx : pad k n x) : pad l n x := by
  induction l generalizing k n with
  | zero => have hk : k = 0 := Nat.eq_zero_of_le_zero h; subst k; exact hx
  | succ l ih =>
    cases k with
    | zero => exact False.elim hx
    | succ k =>
      change x = n % 10 ∨ pad k (n/10) x at hx
      change x = n % 10 ∨ pad l (n/10) x
      exact hx.imp id (ih (Nat.le_of_succ_le_succ h))

theorem output_low_prefix {k a q M x : Nat} (hk : k ≤ 10)
    (h : pad k (a+M) x) :
    pad 10 (if a+10^k*q+M < 10^10 then a+10^k*q+M else a+10^k*q+M-10^10) x := by
  let S := a+10^k*q+M
  have hS : pad k S x := (pad_add_power k (a+M) q x).mpr h |> fun w => by
    simpa [S, Nat.add_right_comm a] using w
  change pad 10 (if S < 10^10 then S else S-10^10) x
  by_cases hc : S < 10^10
  · rw [if_pos hc]
    exact pad_extend hk hS
  · rw [if_neg hc]
    have hz : (S-10^10)+10^k*10^(10-k) = S := by
      rw [← pow_add, Nat.add_sub_of_le hk]
      omega
    have hh := (pad_add_power k (S-10^10) (10^(10-k)) x).mp (hz.symm ▸ hS)
    exact pad_extend hk hh

/-- Once the low k output columns have the conservative requirement, no
unchecked upper column can invalidate the witness. The user supplies the
actual final carry class through the inequalities in cover. -/
theorem h2_from_low_prefix {k a q M d : Nat} {t : Bool} {A : Nat → Prop}
    (hk : k ≤ 10) (hm : M < 10^10) (hp : Pandigital M)
    (support : ∀ x < 10, pad 10 (a+10^k*q) x → A x)
    (cover : ∀ x < 10,
      (if a+10^k*q+M < 10^10 then A x
       else (A x ∨ x = d ∨ (t = true ∧ x = 9)) ∧ x ≠ d+1 ∧ (t = true → x ≠ 0)) →
      pad k (a+M) x) :
    let r := a+10^k*q
    ∃ m < 10^10, Pandigital m ∧ ∀ x < 10,
      if r+m < 10^10 then
        pad 10 r x → (pad 10 r 9 ∨ x ≠ (if t then 9 else d)) → pad 10 (r+m) x
      else (pad 10 r x ∨ x = d ∨ (t = true ∧ x = 9)) →
        x ≠ d+1 → (t = true → x ≠ 0) → pad 10 (r+m-10^10) x := by
  refine ⟨M, hm, hp, ?_⟩
  intro x hx
  by_cases hc : a+10^k*q+M < 10^10
  · rw [if_pos hc]
    intro hxR _
    have w := cover x hx (by rw [if_pos hc]; exact support x hx hxR)
    simpa only [if_pos hc] using output_low_prefix (q := q) hk w
  · rw [if_neg hc]
    intro hxR hd ht
    have w := cover x hx (by
      rw [if_neg hc]
      exact ⟨hxR.imp (support x hx) id, hd, ht⟩)
    simpa only [if_neg hc] using output_low_prefix (q := q) hk w

#print axioms pad_add_power
#print axioms output_low_prefix
#print axioms h2_from_low_prefix
end OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
