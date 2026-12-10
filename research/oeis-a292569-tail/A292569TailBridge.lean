import Mathlib

namespace PandigitalTail

def Pan (n : ℕ) : Prop := ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 n

/-- Either block's digit set is preserved in an accurately padded concatenation. -/
theorem append_mem (k x p : ℕ) (hx : x < 10^k) (hp : p ≠ 0) (d : ℕ)
    (hd : d ∈ Nat.digits 10 x ∨ d ∈ Nat.digits 10 p) :
    d ∈ Nat.digits 10 (x + 10^k*p) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simpa [this] using hd
  | succ k ih =>
    let a := x%10
    let b := x/10
    have ha : a < 10 := Nat.mod_lt _ (by decide)
    have hb : b < 10^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2
      simpa [pow_succ] using hx
    have eqx : a + 10*b = x := by dsimp [a,b]; omega
    have eqy : x + 10^(k+1)*p = a + 10*(b+10^k*p) := by rw [← eqx,pow_succ]; ring
    have pos : b + 10^k*p ≠ 0 := by positivity
    rw [eqy,Nat.digits_add 10 (by decide) a _ ha (Or.inr pos),List.mem_cons]
    rcases hd with hd | hd
    · by_cases h : x = 0
      · simp [h] at hd
      · have nz : a ≠ 0 ∨ b ≠ 0 := by omega
        rw [← eqx, Nat.digits_add 10 (by decide) a b ha nz,List.mem_cons] at hd
        exact hd.imp_right (fun h => ih b hb (Or.inl h))
    · exact Or.inr (ih b hb (Or.inr hd))

def Good (a : ℕ) (d : Fin 10) (m : ℕ) : Prop :=
  a ≤ m ∧ m < 10^10 ∧ Pan m ∧ ∀ j : Fin 10, j ≠ d → (j : ℕ) ∈ Nat.digits 10 (m-a)

set_option maxRecDepth 10000 in
/-- It suffices to find a low block that misses at most one digit; the
high block after the carry supplies that one. No bound on the high block is needed. -/
theorem tail_of_certificate (a p : ℕ) (ha : a ≤ 10^10)
    (h : ∀ d : Fin 10, ∃ m, Good a d m) :
    ∃ m < 10^10, Pan m ∧ Pan (10^10*p + (10^10-a) + m) := by
  have hn : Nat.digits 10 (p+1) ≠ [] := by
    intro e
    have hc := Nat.ofDigits_digits 10 (p+1)
    rw [e] at hc
    simp at hc
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hn
  have hv' : v < 10 := Nat.digits_lt_base (by decide) hv
  let d : Fin 10 := ⟨v,hv'⟩
  obtain ⟨m,hm,hm',hp,hmj⟩ := h d
  refine ⟨m,hm',hp,?_⟩
  intro j
  rw [show 10^10*p + (10^10-a)+m = m-a+10^10*(p+1) by omega]
  refine append_mem 10 (m-a) (p+1) (by omega) (by omega) j.val ?_
  by_cases ej : j = d
  · exact Or.inr (by simpa [ej,d] using hv)
  · exact Or.inl (hmj j ej)
end PandigitalTail
