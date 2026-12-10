import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool04 : List ℕ := [2018635974,2198704356,1759038264,1439872065]
theorem pool04_legal (M : ℕ) (h : M ∈ pool04) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool04, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

