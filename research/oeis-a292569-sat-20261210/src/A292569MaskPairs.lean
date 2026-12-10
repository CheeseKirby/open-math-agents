import A292569TwoDigitsGeneric
namespace A292569MaskPairs
open A292569TwoDigits

abbrev Pair := Finset ℕ × Finset ℕ

def D (r : ℕ) : Finset ℕ := (Finset.range 10).filter fun x => seenB 10 r x = true

theorem mem_D (r x : ℕ) : x ∈ D r ↔ x < 10 ∧ seen 10 r x := by
  simp [D,seenB_correct]

def req0 (S : Finset ℕ) (d : ℕ) (tail : Bool) : Finset ℕ :=
  (Finset.range 10).filter fun x => x ∈ S ∧ (9 ∈ S ∨ x ≠ (if tail then 9 else d))

def req1 (S : Finset ℕ) (d : ℕ) (tail : Bool) : Finset ℕ :=
  (Finset.range 10).filter fun x =>
    (x ∈ S ∨ x = d ∨ (tail=true ∧ x=9)) ∧ x ≠ d+1 ∧ (tail=true → x ≠ 0)

def demand (S : Finset ℕ) (d : ℕ) (tail : Bool) : Pair :=
  (req0 S d tail, req1 S d tail)

def Dominates (strong weak : Pair) : Prop :=
  weak.1 ⊆ strong.1 ∧ weak.2 ⊆ strong.2

def realized (r M : ℕ) (p : Pair) : Prop :=
  if r+M < B then ∀ x ∈ p.1, seen 10 (r+M) x
  else ∀ x ∈ p.2, seen 10 (r+M-B) x

private theorem mem_req0 (r d x : ℕ) (tail : Bool) :
    x ∈ (demand (D r) d tail).1 ↔
      x < 10 ∧ seen 10 r x ∧ (seen 10 r 9 ∨ x ≠ (if tail then 9 else d)) := by
  simp only [demand,req0,Finset.mem_filter,Finset.mem_range,mem_D]
  have h9 : 9 < 10 := by decide
  tauto

private theorem mem_req1 (r d x : ℕ) (tail : Bool) :
    x ∈ (demand (D r) d tail).2 ↔
      x < 10 ∧ (seen 10 r x ∨ x=d ∨ (tail=true ∧ x=9)) ∧
      x ≠ d+1 ∧ (tail=true → x ≠ 0) := by
  simp only [demand,req1,Finset.mem_filter,Finset.mem_range,mem_D]
  tauto

/-- Exact equivalence to the original sufficient masks, not to all witnesses
for the original number-theory question. -/
theorem realized_iff_sufficient (r d : ℕ) (tail : Bool) (M : ℕ) :
    realized r M (demand (D r) d tail) ↔ sufficient r d tail M := by
  unfold realized sufficient
  by_cases hc : r+M<B
  · simp only [if_pos hc,mem_req0]
    constructor
    · intro h x hlt h1 h2
      exact h x ⟨hlt,h1,h2⟩
    · rintro h x ⟨hlt,h1,h2⟩
      exact h x hlt h1 h2
  · simp only [if_neg hc,mem_req1]
    constructor
    · intro h x hlt h1 h2 h3
      exact h x ⟨hlt,h1,h2,h3⟩
    · rintro h x ⟨hlt,h1,h2,h3⟩
      exact h x hlt h1 h2 h3

/-- One witness for the stronger pair covers the weaker regardless of carry. -/
theorem realized_mono {r M : ℕ} {p q : Pair}
    (h : Dominates p q) (hp : realized r M p) : realized r M q := by
  unfold realized at *
  by_cases hc : r+M<B
  · simp only [if_pos hc] at hp ⊢
    exact fun x hx => hp x (h.1 hx)
  · simp only [if_neg hc] at hp ⊢
    exact fun x hx => hp x (h.2 hx)

def admissible (S : Finset ℕ) (d : Fin 9) (tail : Bool) : Prop :=
  tail=false ∨ 9 ∉ S

/-- Abstract checker interface: test only a certified dominating table. -/
theorem h2_of_dominating_table (r : ℕ) (Q : Finset Pair)
    (hCover : ∀ (d : Fin 9) (tail : Bool), admissible (D r) d tail →
      ∃ p ∈ Q, Dominates p (demand (D r) d tail))
    (hTest : ∀ p ∈ Q, ∃ M < B, Pandigital M ∧ realized r M p)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail=false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M := by
  have ht' : admissible (D r) ⟨d,hd⟩ tail := by simpa [admissible,mem_D] using ht
  obtain ⟨p,hp,hdom⟩ := hCover ⟨d,hd⟩ tail ht'
  obtain ⟨M,hM,hpand,hreal⟩ := hTest p hp
  exact ⟨M,hM,hpand,(realized_iff_sufficient r d tail M).1 (realized_mono hdom hreal)⟩

#print axioms realized_iff_sufficient
#print axioms h2_of_dominating_table
end A292569MaskPairs

