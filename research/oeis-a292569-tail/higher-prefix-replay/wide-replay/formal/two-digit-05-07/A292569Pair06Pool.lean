import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool06 : List ℕ := [2198704356,2018635974,1809243576,1023456789]
theorem pool06_legal (M : ℕ) (h : M ∈ pool06) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool06, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

