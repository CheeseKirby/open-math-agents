import A292569TwoDigitsGeneric
namespace A292569TwoDigits
def pool08 : List ℕ := [7935216480,1832694750,9805327641,2064751398,5089173642,1726350894,9431608725,4180953276,5874039216,2198704356,7312064958,4926817305]
theorem pool08_legal (M : ℕ) (h : M ∈ pool08) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool08, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

end A292569TwoDigits

