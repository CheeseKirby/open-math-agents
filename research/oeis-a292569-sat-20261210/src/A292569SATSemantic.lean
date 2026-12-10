import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Data.Bool.Basic
namespace A292569SATSemantic

inductive Atom
  | input (i a : Nat)
  | out (w i d : Nat)
  | carry (w i : Nat)
  | missing (w d : Nat)
  deriving DecidableEq
abbrev Lit := Atom × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
def pos (v : Atom) : Lit := (v,true)
def neg (v : Atom) : Lit := (v,false)
def Holds (v : Atom → Bool) (l : Lit) : Prop := v l.1 = l.2
def ClauseSat (v : Atom → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l
def Sat (v : Atom → Bool) (f : CNF) : Prop := ∀ c ∈ f, ClauseSat v c
def pairs : List Atom → CNF
  | [] => []
  | x::xs => (xs.map fun y => [neg x,neg y]) ++ pairs xs

theorem mem_pairs (c : Clause) (xs : List Atom) (h : c ∈ pairs xs) :
    ∃ x ∈ xs, ∃ y ∈ xs, c = [neg x,neg y] := by
  induction xs with
  | nil => simp [pairs] at h
  | cons a as ih =>
    simp only [pairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨y,hy,rfl⟩ | h
    · exact ⟨a,by simp,y,List.mem_cons_of_mem _ hy,rfl⟩
    · obtain ⟨x,hx,y,hy,e⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,e⟩

theorem mem_pairs_distinct (c : Clause) (xs : List Atom) (nd : xs.Nodup)
    (h : c ∈ pairs xs) : ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ c = [neg x,neg y] := by
  induction xs with
  | nil => simp [pairs] at h
  | cons a as ih =>
    have ndu := List.nodup_cons.mp nd
    simp only [pairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨y,hy,rfl⟩ | h
    · exact ⟨a,by simp,y,List.mem_cons_of_mem _ hy,fun he => ndu.1 (he ▸ hy),rfl⟩
    · obtain ⟨x,hx,y,hy,hn,e⟩ := ih ndu.2 h
      exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,hn,e⟩

def onehot (xs : List Atom) : CNF := xs.map pos :: pairs xs

theorem sat_onehot (v : Atom → Bool) (xs : List Atom)
    (nd : xs.Nodup) (h : ∃ i ∈ xs, v i = true)
    (uniq : ∀ x ∈ xs, ∀ y ∈ xs, v x = true → v y = true → x = y) : Sat v (onehot xs) := by
  intro c hc
  simp only [onehot,List.mem_cons] at hc
  rcases hc with rfl | hc
  · rcases h with ⟨i,hi,ht⟩
    exact ⟨pos i,List.mem_map.mpr ⟨i,hi,rfl⟩,ht⟩
  · obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_pairs_distinct c xs nd hc
    by_cases q : v x = true
    · have hy' : v y = false := by
        cases hyy : v y <;> simp
        have e := uniq x hx y hy q hyy
        exact (hne e).elim
      exact ⟨neg y,by simp,hy'⟩
    · exact ⟨neg x,by simp,by cases h : v x <;> simp_all [Holds,neg]⟩

def valuation (n : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat) : Atom → Bool
  | .input i a => x i == a
  | .out w i d => o w i == d
  | .carry w i => c w i == 1
  | .missing w d => !(List.range n).any (fun i => o w i == d)

def transition (w i a ad : Nat) (b : Bool) : CNF :=
  let s := a + ad + b.toNat
  let g := [neg (.input i a),(.carry w i,!b)]
  [g ++ [pos (.out w i (s%10))], g ++ [(.carry w (i+1), decide (10 ≤ s))]]

theorem sat_transition (n : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w i a ad : Nat) (b : Bool) (hc : c w i ≤ 1)
    (ho : o w i = (x i+ad+c w i)%10) (ht : c w (i+1) = (x i+ad+c w i)/10)
    (hd : x i < 10) (ha : ad < 10) :
    Sat (valuation n x o c) (transition w i a ad b) := by
  intro C hin
  by_cases h : x i = a
  · by_cases hb : c w i = b.toNat
    · have hout : Holds (valuation n x o c) (pos (.out w i ((a+ad+b.toNat)%10))) := by simp [Holds,valuation,pos,ho,h,hb]
      have hcarr : Holds (valuation n x o c) (.carry w (i+1), decide (10 ≤ a+ad+b.toNat)) := by
        simp only [Holds,valuation,ht,h,hb]
        have hbd : b.toNat ≤ 1 := by cases b <;> decide
        have hlt : a+ad+b.toNat < 20 := by omega
        by_cases hh : 10 ≤ a+ad+b.toNat
        · have e : (a+ad+b.toNat)/10=1 := by omega
          simp [hh,e]
        · have e : (a+ad+b.toNat)/10=0 := by omega
          simp [hh,e]
      simp only [transition,List.mem_cons,List.not_mem_nil,or_false] at hin
      rcases hin with rfl | rfl
      · exact ⟨_,by simp,hout⟩
      · exact ⟨_,by simp,hcarr⟩
    · have hh : Holds (valuation n x o c) (.carry w i,!b) := by
        cases b <;> simp_all [Holds,valuation] <;> omega
      simp only [transition,List.mem_cons,List.not_mem_nil,or_false] at hin
      rcases hin with rfl | rfl <;> exact ⟨_,by simp,hh⟩
  · have hh : Holds (valuation n x o c) (neg (.input i a)) := by simp [Holds,valuation,neg,h]
    simp only [transition,List.mem_cons,List.not_mem_nil,or_false] at hin
    rcases hin with rfl | rfl <;> exact ⟨_,by simp,hh⟩

def missing (n w d : Nat) : CNF :=
 (pos (.missing w d) :: (List.range n).map (fun i => pos (.out w i d))) ::
 (List.range n).map (fun i => [neg (.missing w d),neg (.out w i d)])

theorem eval_missing (n : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat) (w d : Nat) :
    Holds (valuation n x o c) (pos (.missing w d)) ↔ ∀ i < n, o w i ≠ d := by
  simp [Holds,valuation,pos,List.any_eq_false]

theorem sat_missing (n : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat) (w d : Nat) :
    Sat (valuation n x o c) (missing n w d) := by
  intro C hC
  simp only [missing,List.mem_cons,List.mem_map,List.mem_range] at hC
  rcases hC with rfl | ⟨i,hi,rfl⟩
  · by_cases hd : ∃ j < n, o w j = d
    · obtain ⟨j,hj,he⟩ := hd
      exact ⟨pos (.out w j d),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩),by simp [Holds,valuation,pos,he]⟩
    · exact ⟨pos (.missing w d),by simp,(eval_missing ..).2 (by intro i hi he; exact hd ⟨i,hi,he⟩)⟩
  · by_cases hh : o w i = d
    · refine ⟨neg (.missing w d),by simp,?_⟩
      have e : (List.range n).any (fun i => o w i == d) = true :=
        List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [hh]⟩
      simp [Holds,valuation,neg,e]
    · exact ⟨neg (.out w i d),by simp,by simp [Holds,valuation,neg,hh]⟩

def failures (n w : Nat) (r0 r1 : List Nat) : CNF :=
  [pos (.carry w n)::r0.map (fun d => pos (.missing w d)),
   neg (.carry w n)::r1.map (fun d => pos (.missing w d))]

theorem sat_failures (n : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w : Nat) (r0 r1 : List Nat) (hc : c w n ≤ 1)
    (hf : ∃ d ∈ (if c w n=0 then r0 else r1), ∀ i < n, o w i ≠ d) :
    Sat (valuation n x o c) (failures n w r0 r1) := by
  intro C hC
  simp only [failures,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl
  · by_cases h : c w n=0
    · obtain ⟨d,hd,hm⟩ := hf
      rw [if_pos h] at hd
      exact ⟨pos (.missing w d),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,hd,rfl⟩),(eval_missing ..).2 hm⟩
    · have h1 : c w n=1 := by omega
      exact ⟨pos (.carry w n),by simp,by simp [Holds,valuation,pos,h1]⟩
  · by_cases h : c w n=0
    · exact ⟨neg (.carry w n),by simp,by simp [Holds,valuation,neg,h]⟩
    · obtain ⟨d,hd,hm⟩ := hf
      rw [if_neg h] at hd
      exact ⟨pos (.missing w d),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,hd,rfl⟩),(eval_missing ..).2 hm⟩

def transitionFirst (w a ad : Nat) (b : Bool) : CNF :=
  let s := a + ad + b.toNat
  [[neg (.input 0 a),pos (.out w 0 (s%10))],
   [neg (.input 0 a),(.carry w 1, decide (10 ≤ s))]]

theorem sat_transitionFirst (n : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w a ad : Nat) (b : Bool) (hc : c w 0 = b.toNat)
    (ho : o w 0 = (x 0+ad+c w 0)%10) (ht : c w 1 = (x 0+ad+c w 0)/10)
    (hd : x 0 < 10) (ha : ad < 10) :
    Sat (valuation n x o c) (transitionFirst w a ad b) := by
  have hbound : c w 0 ≤ 1 := by rw [hc]; cases b <;> decide
  have hs := sat_transition n x o c w 0 a ad b hbound ho ht hd ha
  have hf : ¬ Holds (valuation n x o c) (.carry w 0,!b) := by
    cases b <;> simp [Holds,valuation,hc]
  have aux (l : Lit) (hq : ClauseSat (valuation n x o c) [neg (.input 0 a),(.carry w 0,!b),l]) :
      ClauseSat (valuation n x o c) [neg (.input 0 a),l] := by
    rcases hq with ⟨z,hz,hz'⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨_,by simp,hz'⟩
    · exact (hf hz').elim
    · exact ⟨_,by simp,hz'⟩
  intro C hC
  simp only [transitionFirst,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl <;> exact aux _ (hs _ (by simp [transition]))

def gap (v : Atom → Bool) (d : Atom) : _root_.Sat.Valuation :=
  fun _ => v d = true

abbrev SA := _root_.Sat.Literal
abbrev SF := _root_.Sat.Fmla
def readAtom (schema : Array Atom) (i : Nat) : Atom := schema[i]?.getD (.input 0 0)
def readLit (schema : Array Atom) : SA → Lit
  | .pos i => pos (readAtom schema i)
  | .neg i => neg (readAtom schema i)
def readFmla (schema : Array Atom) (f : SF) : CNF := f.map (fun c => List.map (readLit schema) c)
def Lift (schema : Array Atom) (v : Atom → Bool) : _root_.Sat.Valuation :=
  fun i => v (readAtom schema i) = true

theorem lit_sound (schema : Array Atom) (v : Atom → Bool) (l : SA) :
    Holds v (readLit schema l) ↔ ¬ (Lift schema v).neg l := by
  cases l <;> simp [Holds,readLit,pos,neg,Lift,_root_.Sat.Valuation.neg]

theorem clause_sound (schema : Array Atom) (v : Atom → Bool)
    (c : _root_.Sat.Clause) (h : ClauseSat v (List.map (readLit schema) c)) :
    (Lift schema v).satisfies c := by
  induction c with
  | nil => rcases h with ⟨l,hl,_⟩; simp at hl
  | cons a as ih =>
    rcases h with ⟨l,hl,ht⟩
    change (Lift schema v).neg a → (Lift schema v).satisfies as
    intro ha
    simp only [List.map_cons,List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ((lit_sound schema v a).1 ht ha).elim
    · exact ih ⟨l,hl,ht⟩

theorem lift_sat (schema : Array Atom) (v : Atom → Bool) (f : SF)
    (h : Sat v (readFmla schema f)) : (Lift schema v).satisfies_fmla f :=
  ⟨fun c hc => clause_sound schema v c (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩

#print axioms lift_sat
#print axioms sat_transitionFirst
#print axioms sat_failures
end A292569SATSemantic


