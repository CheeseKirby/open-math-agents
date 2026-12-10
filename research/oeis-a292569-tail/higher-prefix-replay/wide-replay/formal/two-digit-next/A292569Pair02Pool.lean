import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool02 : List ℕ := [2198704356,1832694750,7312064958,3850479261]
theorem pool02_legal (M : ℕ) (h : M ∈ pool02) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool02, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

