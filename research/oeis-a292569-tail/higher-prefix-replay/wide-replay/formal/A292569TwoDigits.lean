import Mathlib

namespace A292569TwoDigits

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

def twoDigits (a b : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1,r => (r % 10 = a ∨ r % 10 = b) ∧ twoDigits a b n (r/10)

def expandTwo (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,u => (if u%2=0 then a else b) + 10*expandTwo a b n (u/2)

theorem expand_surjective (a b n r : ℕ) (hr : r < 10^n) (h : twoDigits a b n r) :
    ∃ u < 2^n, expandTwo a b n u = r := by
  induction n generalizing r with
  | zero => exact ⟨0, by decide, by change 0=r; simp at hr; omega⟩
  | succ n ih =>
    obtain ⟨h0,hq⟩ := h
    have hrq : r/10 < 10^n := by rw [pow_succ] at hr; omega
    obtain ⟨u,hu,he⟩ := ih (r/10) hrq hq
    rcases h0 with h0 | h0
    · refine ⟨2*u, by rw [pow_succ]; omega, ?_⟩
      have e : (2*u)/2=u := by omega
      rw [expandTwo,e,he,if_pos (by omega)]
      omega
    · refine ⟨2*u+1, by rw [pow_succ]; omega, ?_⟩
      have e : (2*u+1)/2=u := by omega
      rw [expandTwo,e,he,if_neg (by omega)]
      omega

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

def checkQuery (pool : List ℕ) (r d : ℕ) (tail : Bool) : Bool :=
  (tail && seenB 10 r 9) || pool.any (fun M => (List.range 10).all (checkDigit r d tail M))

theorem checkQuery_legal (pool : List ℕ)
    (hl : ∀ M ∈ pool, M < B ∧ Pandigital M)
    (r d : ℕ) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9)
    (h : checkQuery pool r d tail = true) : ∃ M < B, Pandigital M ∧ sufficient r d tail M := by
  simp only [checkQuery,Bool.or_eq_true,Bool.and_eq_true,seenB_correct] at h
  rcases h with h | h
  · rcases ht with ht | ht
    · rw [ht] at h
      simp at h
    · exact (ht h.2).elim
  · obtain ⟨M,hM,ho⟩ := List.any_eq_true.mp h
    obtain ⟨hb,hp⟩ := hl M hM
    exact ⟨M,hb,hp,sufficient_of_check r d tail M ho⟩

/-- Check exact two-letter support; constant words are intentionally skipped.
Every written column is counted, including zeros above the printed digits. -/
def checkIndex (a b : ℕ) (pool : List ℕ) (i : ℕ) : Bool :=
  let r := expandTwo a b 10 i
  !(seenB 10 r a && seenB 10 r b) ||
    (List.range 9).all (fun d => checkQuery pool r d false && checkQuery pool r d true)

def checkBlock (a b : ℕ) (pool : List ℕ) (q : ℕ) : Bool :=
  (List.range 16).all fun k => checkIndex a b pool (16*q+k)

theorem all_indices (a b : ℕ) (pool : List ℕ) (hblocks : ∀ q < 64, checkBlock a b pool q = true)
    (i : ℕ) (hi : i < 1024) : checkIndex a b pool i = true := by
  have h := hblocks (i/16) (by omega)
  have hh := (List.all_eq_true.mp h) (i%16) (List.mem_range.mpr (by omega))
  rwa [show 16*(i/16)+(i%16)=i by omega] at hh

/-- Generic, small trusted checker interface for any pair of decimal digits
and any finite pool. The numerical obligations are only closed Boolean blocks. -/
theorem twoDigits_H2 (a b : ℕ) (pool : List ℕ)
    (hl : ∀ M ∈ pool, M < B ∧ Pandigital M)
    (hblocks : ∀ q < 64, checkBlock a b pool q = true)
    (r : ℕ) (hr : r < B) (hz : twoDigits a b 10 r) (ha : seen 10 r a) (hb : seen 10 r b)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M := by
  obtain ⟨i,hi,he⟩ := expand_surjective a b 10 r hr hz
  have h := all_indices a b pool hblocks i (by exact hi)
  unfold checkIndex at h
  simp only [he,(seenB_correct _ _ _).2 ha,(seenB_correct _ _ _).2 hb,
    Bool.and_self,Bool.not_true,Bool.false_or] at h
  have qq := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  rw [Bool.and_eq_true] at qq
  apply checkQuery_legal pool hl r d tail ht
  cases tail
  · exact qq.1
  · exact qq.2

def pool01 : List ℕ := [4350981726,2709138546,7894560231]

theorem pool01_legal (M : ℕ) (h : M ∈ pool01) : M < B ∧ Pandigital M := by
  have aux : ∀ q ∈ pool01, q < B ∧ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 q := by
    decide
  obtain ⟨hc,hp⟩ := aux M h
  exact ⟨hc,fun d hd => hp ⟨d,hd⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks01 (q : ℕ) (hq : q < 64) : checkBlock 0 1 pool01 q = true := by
  interval_cases q <;> decide

/-- Exact A292569 H2 for the 1022 padded ten-column words with both 0 and 1:
all 18 admissible pivot/tail conditions per nonconstant word. -/
theorem zeroOne_H2 (r : ℕ) (hr : r < B) (hz : twoDigits 0 1 10 r)
    (h0 : seen 10 r 0) (h1 : seen 10 r 1)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M :=
  twoDigits_H2 0 1 pool01 pool01_legal blocks01 r hr hz h0 h1 d hd tail ht

#print axioms twoDigits_H2
#print axioms zeroOne_H2
end A292569TwoDigits

