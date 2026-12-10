import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool03 : List ℕ := [5734026981,5870143629,4926817305,1023456789]
theorem pool03_legal (M : ℕ) (h : M ∈ pool03) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool03, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

