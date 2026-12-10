import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool24 : List ℕ := [2198704356,4987102635,4968312750]
theorem pool24_legal (M : ℕ) (h : M ∈ pool24) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool24, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

