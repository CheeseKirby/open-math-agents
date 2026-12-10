import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool05 : List ℕ := [2317684950,3701452698,3841702965]
theorem pool05_legal (M : ℕ) (h : M ∈ pool05) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool05, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

