import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool13 : List ℕ := [4197235806,5826403179,1538796420]
theorem pool13_legal (M : ℕ) (h : M ∈ pool13) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool13, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

