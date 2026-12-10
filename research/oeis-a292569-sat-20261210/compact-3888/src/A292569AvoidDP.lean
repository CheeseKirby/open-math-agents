import Mathlib
namespace A292569AvoidDP

/-- All lists run from the least significant column toward the highest. -/
def replay : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | a::as, m::ms, cin =>
    let s := a+m+cin
    let t := replay as ms (s/10)
    (s%10::t.1,t.2)
  | _, _, cin => ([],cin)

abbrev permits (forbidden : Option ℕ) (x : ℕ) : Prop :=
  forbidden ≠ some x

def accepts (alphabet : List ℕ) (forbidden : Option ℕ) (cout : ℕ) :
    List ℕ → Finset ℕ → ℕ → Bool
  | [], need, cin => decide (need = ∅ ∧ cin = cout)
  | m::ms, need, cin => alphabet.any fun a =>
    let s := a+m+cin
    decide (permits forbidden (s%10)) &&
      accepts alphabet forbidden cout ms (need.erase a) (s/10)

theorem accepts_spec (alphabet : List ℕ) (forbidden : Option ℕ) (cout : ℕ)
    (ms : List ℕ) (need : Finset ℕ) (cin : ℕ) :
    accepts alphabet forbidden cout ms need cin = true ↔
    ∃ inp : List ℕ,
      inp.length = ms.length ∧ (∀ a ∈ inp, a ∈ alphabet) ∧
      (∀ a ∈ need, a ∈ inp) ∧
      (replay inp ms cin).2 = cout ∧
      (∀ x ∈ (replay inp ms cin).1, permits forbidden x) := by
  induction ms generalizing need cin with
  | nil =>
    constructor
    · intro h
      have hh : need = ∅ ∧ cin = cout := of_decide_eq_true h
      rcases hh with ⟨rfl,rfl⟩
      exact ⟨[], rfl, by simp, by simp, rfl, by simp [replay]⟩
    · rintro ⟨inp,hl,hα,hn,hc,hf⟩
      cases inp with
      | nil =>
        have he : need = ∅ := by
          ext x
          specialize hn x
          simp at hn ⊢
          exact hn
        simpa [accepts,he,replay] using hc
      | cons a as => simp at hl
  | cons m ms ih =>
    simp only [accepts, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨a,ha,hallow,inp,hlen,halph,hneeded,hcarry,hforbid⟩
      refine ⟨a::inp, by simpa using hlen, ?_, ?_, hcarry, ?_⟩
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ha
        · exact halph t ht
      · intro t ht
        by_cases e : t = a
        · simp [e]
        · exact List.mem_cons_of_mem _ (hneeded t (Finset.mem_erase.2 ⟨e,ht⟩))
      · intro x hx
        change x ∈ (a+m+cin)%10 :: (replay inp ms ((a+m+cin)/10)).1 at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hallow
        · exact hforbid x hx
    · rintro ⟨inp,hlen,halph,hneeded,hcarry,hforbid⟩
      cases inp with
      | nil => simp at hlen
      | cons a inp =>
        refine ⟨a,halph a (by simp), hforbid ((a+m+cin)%10) (by simp [replay]),
          inp, by simpa using hlen, ?_, ?_, hcarry, ?_⟩
        · exact fun t ht => halph t (List.mem_cons_of_mem _ ht)
        · intro t ht
          obtain ⟨hne,hn⟩ := Finset.mem_erase.1 ht
          rcases List.mem_cons.1 (hneeded t hn) with he | he
          · exact (hne he).elim
          · exact he
        · intro x hx
          apply hforbid x
          change x ∈ (a+m+cin)%10 :: (replay inp ms ((a+m+cin)/10)).1
          exact List.mem_cons_of_mem _ hx

/-- If no legal completion with the same final carry can avoid digit x, then
every legal completion with that carry emits x somewhere in the suffix. -/
theorem noAvoid_forces (alphabet : List ℕ) (need : Finset ℕ) (ms inp : List ℕ)
    (cin cout x : ℕ)
    (hlen : inp.length = ms.length) (halph : ∀ a ∈ inp, a ∈ alphabet)
    (hneed : ∀ a ∈ need, a ∈ inp) (hcarry : (replay inp ms cin).2 = cout)
    (hnone : accepts alphabet (some x) cout ms need cin = false) :
    x ∈ (replay inp ms cin).1 := by
  by_contra h
  have hh : accepts alphabet (some x) cout ms need cin = true :=
    (accepts_spec _ _ _ _ _ _).2 ⟨inp,hlen,halph,hneed,hcarry,fun y hy hj =>
      h ((Option.some.inj hj).symm ▸ hy)⟩
  rw [hnone] at hh
  contradiction

/-- A fixed-witness branch covers every completion, at either possible carry,
if each demanded digit is already emitted or cannot be avoided. -/
theorem covers_of_noAvoid (alphabet : List ℕ) (need preMask : Finset ℕ) (required : ℕ → Finset ℕ)
    (ms inp : List ℕ) (cin : ℕ)
    (hlen : inp.length = ms.length) (halph : ∀ a ∈ inp, a ∈ alphabet)
    (hneed : ∀ a ∈ need, a ∈ inp)
    (certificate : ∀ cout x, x ∈ required cout →
      x ∈ preMask ∨ accepts alphabet (some x) cout ms need cin = false) :
    ∀ x ∈ required (replay inp ms cin).2, x ∈ preMask ∨ x ∈ (replay inp ms cin).1 := by
  intro x hx
  rcases certificate _ x hx with h | h
  · exact Or.inl h
  · exact Or.inr (noAvoid_forces alphabet need ms inp cin _ x hlen halph hneed rfl h)

/-- Completeness of a fixed witness at a trie node: the avoid test is not just
sufficient but exact when the witness, carry, and legal completion set are fixed. -/
theorem covers_iff_noAvoid (alphabet : List ℕ) (need preMask : Finset ℕ)
    (required : ℕ → Finset ℕ) (ms : List ℕ) (cin : ℕ) :
    (∀ inp : List ℕ, inp.length = ms.length →
      (∀ a ∈ inp, a ∈ alphabet) → (∀ a ∈ need, a ∈ inp) →
      ∀ x ∈ required (replay inp ms cin).2, x ∈ preMask ∨ x ∈ (replay inp ms cin).1)
    ↔ (∀ cout x, x ∈ required cout →
      x ∈ preMask ∨ accepts alphabet (some x) cout ms need cin = false) := by
  constructor
  · intro h cout x hx
    by_cases hp : x ∈ preMask
    · exact Or.inl hp
    · refine Or.inr ?_
      cases hh : accepts alphabet (some x) cout ms need cin with
      | false => rfl
      | true =>
        obtain ⟨inp,hl,ha,hn,ho,he⟩ := (accepts_spec alphabet (some x) cout ms need cin).1 hh
        have hx' : x ∈ required (replay inp ms cin).2 := by rwa [ho]
        have hit := (h inp hl ha hn x hx').resolve_left hp
        exact ((he x hit) rfl).elim
  · intro h inp hl ha hn
    exact covers_of_noAvoid alphabet need preMask required ms inp cin hl ha hn h

#print axioms covers_iff_noAvoid

#print axioms accepts_spec
#print axioms covers_of_noAvoid
end A292569AvoidDP

