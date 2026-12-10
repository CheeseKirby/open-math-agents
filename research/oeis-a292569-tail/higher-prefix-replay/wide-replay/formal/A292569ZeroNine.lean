import Mathlib

namespace A292569ZeroNine

abbrev B : ℕ := 10^10

def seen : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => False
  | k+1,r,x => x = r % 10 ∨ seen k (r/10) x

def seenB : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1,r,x => (x == r % 10) || seenB k (r/10) x

theorem seenB_correct (n r x : ℕ) : seenB n r x = true ↔ seen n r x := by
  induction n generalizing r with
  | zero => simp [seenB,seen]
  | succ n ih => simp [seenB,seen,ih]

def zeroNine : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1,r => (r % 10 = 0 ∨ r % 10 = 9) ∧ zeroNine n (r/10)

def expand : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,u => 9*(u%2) + 10*expand n (u/2)

theorem expand_surjective (n r : ℕ) (hr : r < 10^n) (h : zeroNine n r) :
    ∃ u < 2^n, expand n u = r := by
  induction n generalizing r with
  | zero => exact ⟨0, by decide, by change 0=r; simp at hr; omega⟩
  | succ n ih =>
    obtain ⟨h0,hq⟩ := h
    have hrq : r/10 < 10^n := by rw [pow_succ] at hr; omega
    obtain ⟨u,hu,he⟩ := ih (r/10) hrq hq
    rcases h0 with h0 | h0
    · refine ⟨2*u, by rw [pow_succ]; omega, ?_⟩
      have e : (2*u)/2=u := by omega
      rw [expand,e,he]; omega
    · refine ⟨2*u+1, by rw [pow_succ]; omega, ?_⟩
      have e : (2*u+1)/2=u := by omega
      rw [expand,e,he]; omega

def Pandigital (M : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 M

def sufficient (r d : ℕ) (tail : Bool) (M : ℕ) : Prop :=
  ∀ x < 10, if r+M < B then
    seen 10 r x → (seen 10 r 9 ∨ x ≠ (if tail then 9 else d)) → seen 10 (r+M) x
  else
    (seen 10 r x ∨ x=d ∨ (tail=true ∧ x=9)) →
    x ≠ d+1 → (tail=true → x ≠ 0) → seen 10 (r+M-B) x

def checkDigit (r d : ℕ) (tail : Bool) (M x : ℕ) : Bool :=
  if r+M < B then
    !(seenB 10 r x && (seenB 10 r 9 || !(x == (if tail then 9 else d)))) ||
    seenB 10 (r+M) x
  else
    !((seenB 10 r x || (x == d) || (tail && (x == 9))) &&
      !(x == d+1) && (!tail || !(x == 0))) || seenB 10 (r+M-B) x

theorem checkDigit_correct (r d : ℕ) (tail : Bool) (M x : ℕ)
    (hc : checkDigit r d tail M x = true) :
    if r+M < B then
      seen 10 r x → (seen 10 r 9 ∨ x ≠ (if tail then 9 else d)) → seen 10 (r+M) x
    else
      (seen 10 r x ∨ x=d ∨ (tail=true ∧ x=9)) →
      x ≠ d+1 → (tail=true → x ≠ 0) → seen 10 (r+M-B) x := by
  unfold checkDigit at hc
  by_cases hsmall : r+M < B
  · simp only [if_pos hsmall,Bool.or_eq_true] at hc
    rw [if_pos hsmall]
    intro h1 h2
    rcases hc with hc | hc
    · have h1' := (seenB_correct _ _ _).2 h1
      have h2' : (seenB 10 r 9 || !(x == (if tail then 9 else d))) = true := by
        rcases h2 with h9 | hneq
        · simp [(seenB_correct _ _ _).2 h9]
        · have f : (x == (if tail then 9 else d)) = false := by simpa using hneq
          simp [f]
      simp [h1',h2'] at hc
    · exact (seenB_correct _ _ _).1 hc
  · simp only [if_neg hsmall,Bool.or_eq_true] at hc
    rw [if_neg hsmall]
    intro h1 h2 h3
    rcases hc with hc | hc
    · have ha : (seenB 10 r x || (x == d) || (tail && (x == 9))) = true := by
        rcases h1 with h | h | ⟨ht,hx⟩
        · simp [(seenB_correct _ _ _).2 h]
        · simp [h]
        · simp [ht,hx]
      have hb : (x == d+1) = false := by simpa using h2
      have hlast : (!tail || !(x == 0)) = true := by
        cases tail
        · rfl
        · have hf : (x == 0) = false := by simpa using h3 rfl
          simp [hf]
      simp [ha,hb,hlast] at hc
    · exact (seenB_correct _ _ _).1 hc

theorem sufficient_of_check (r d : ℕ) (tail : Bool) (M : ℕ)
    (hc : (List.range 10).all (checkDigit r d tail M) = true) : sufficient r d tail M := by
  intro x hx
  exact checkDigit_correct r d tail M x
    ((List.all_eq_true.mp hc) x (List.mem_range.mpr hx))

def pool : List ℕ :=
  [8947236510, 1036425789, 1062573894, 2895367041, 6104537289,
   1249635870, 7259683041, 4968312750]

theorem pool_legal (M : ℕ) (h : M ∈ pool) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hb,hp⟩ := aux M h
  exact ⟨hb,fun d hd => hp ⟨d,hd⟩⟩

def checkQuery (r d : ℕ) (tail : Bool) : Bool :=
  (tail && seenB 10 r 9) || pool.any (fun M => (List.range 10).all (checkDigit r d tail M))

theorem checkQuery_legal (r d : ℕ) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9)
    (h : checkQuery r d tail = true) : ∃ M < B, Pandigital M ∧ sufficient r d tail M := by
  simp only [checkQuery,Bool.or_eq_true,Bool.and_eq_true,seenB_correct] at h
  rcases h with h | h
  · rcases ht with ht | ht
    · rw [ht] at h
      simp at h
    · exact (ht h.2).elim
  · obtain ⟨M,hM,ho⟩ := List.any_eq_true.mp h
    obtain ⟨hb,hp⟩ := pool_legal M hM
    exact ⟨M,hb,hp,sufficient_of_check r d tail M ho⟩

def checkIndex (i : ℕ) : Bool :=
  let r := expand 10 i
  (List.range 9).all (fun d => checkQuery r d false && checkQuery r d true)

def checkBlock (q : ℕ) : Bool := (List.range 16).all fun k => checkIndex (16*q+k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checkAll (q : ℕ) (hq : q < 64) : checkBlock q = true := by
  interval_cases q <;> decide

theorem all_indices (i : ℕ) (hi : i < 1024) : checkIndex i = true := by
  have h := checkAll (i/16) (by omega)
  have hh := (List.all_eq_true.mp h) (i%16) (List.mem_range.mpr (by omega))
  rwa [show 16*(i/16)+(i%16)=i by omega] at hh

/-- Exact H2 condition restricted to ten-column words with digits in {0,9}.
All 1024 binary position words and every admissible pivot/tail are checked
by kernel reduction against the eight fixed, separately checked addends. -/
theorem zeroNine_H2 (r : ℕ) (hr : r < B) (hz : zeroNine 10 r)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M := by
  obtain ⟨i,hi,he⟩ := expand_surjective 10 r hr hz
  have h := all_indices i (by exact hi)
  unfold checkIndex at h
  have qq := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  rw [he,Bool.and_eq_true] at qq
  apply checkQuery_legal r d tail ht
  cases tail
  · exact qq.1
  · exact qq.2

#print axioms zeroNine_H2
end A292569ZeroNine

