import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool27 : List ℕ := [2014938675,1439872065]
theorem pool27_legal (M : ℕ) (h : M ∈ pool27) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool27, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

