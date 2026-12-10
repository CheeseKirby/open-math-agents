import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool07 : List ℕ := [1832694750,1695748320,7206958314,1726350894,8279301546,2018635974,6571438902,2709431658]
theorem pool07_legal (M : ℕ) (h : M ∈ pool07) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool07, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

