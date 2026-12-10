import A292569TwoDigitsGeneric
namespace A292569TwoDigits

def constWord (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => a + 10 * constWord a n

theorem expandSame (a n i : ℕ) : expandTwo a a n i = constWord a n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [expandTwo,constWord,ih]

def constPool : List ℕ := [1023456789,1439872065,1094382765,8902753146]

theorem constPool_legal (M : ℕ) (h : M ∈ constPool) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ constPool, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

def checkConst (a : ℕ) : Bool :=
  (List.range 9).all (fun d => checkQuery constPool (constWord a 10) d false &&
    checkQuery constPool (constWord a 10) d true)

set_option maxRecDepth 8192 in
theorem const_checked (a : ℕ) (ha : a < 10) : checkConst a = true := by
  interval_cases a <;> decide

/-- The exact H2 sufficient condition when every padded decimal digit is a. -/
theorem singleDigit_H2 (a r : ℕ) (ha : a < 10) (hr : r < B) (hz : twoDigits a a 10 r)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M := by
  obtain ⟨i,_,hi⟩ := expand_surjective a a 10 r hr hz
  rw [expandSame] at hi
  have hc := const_checked a ha
  unfold checkConst at hc
  have h := List.all_eq_true.mp hc d (List.mem_range.mpr hd)
  rw [hi,Bool.and_eq_true] at h
  apply checkQuery_legal constPool constPool_legal r d tail ht
  cases tail
  · exact h.1
  · exact h.2

#print axioms singleDigit_H2
end A292569TwoDigits

