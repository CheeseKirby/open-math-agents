import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Data.List.Nodup

/-! SAT arithmetic semantics independent of the number of low-prefix choices.
The "missing" bits may be under-approximations.  The generated clauses never treat
a claimed-missing digit as a seen digit, and do not require all truly missing digits
to be claimed. -/
namespace A292569SATCompactLogic

inductive Atom
  | choose (l : Nat)
  | input (i a : Nat)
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
def val (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat) : Atom → Bool
  | .choose l => t == l
  | .input i a => x i == a
  | .carry w i => c w i == 1
  | .missing w d => !(List.range n).any (fun i => o w i == d)

theorem cat {v : Atom → Bool} {a b : CNF} (ha : Sat v a) (hb : Sat v b) : Sat v (a++b) := by
  intro C hC
  rcases List.mem_append.mp hC with h | h
  · exact ha C h
  · exact hb C h

theorem gather {α : Type} {v : Atom → Bool} (xs : List α) (f : α → CNF)
    (h : ∀ a ∈ xs, Sat v (f a)) : Sat v (xs.flatMap f) := by
  intro C hC
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hC
  exact h a ha C hc

def clausePair (w i a : Nat) (b : Bool) : List Lit := [neg (.input i a),(.carry w i,!b)]
def carryLocal (w i a m : Nat) : CNF :=
  if a+m=9 then [
    clausePair w i a false ++ [neg (.carry w (i+1))],
    clausePair w i a true ++ [pos (.carry w (i+1))]]
  else [[neg (.input i a),(.carry w (i+1),decide (10≤a+m))]]
def forbidPresent (w i a m : Nat) (b : Bool) : Clause :=
  neg (.missing w ((a+m+b.toNat)%10)) :: clausePair w i a b

theorem not_selected_input (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat) (i a : Nat)
    (h : x i ≠ a) : Holds (val n t x o c) (neg (.input i a)) := by simp [Holds,val,neg,h]

theorem carry_literal (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat) (w i : Nat) (b : Bool)
    (hc : c w i ≤ 1) (h : c w i ≠ b.toNat) :
    Holds (val n t x o c) (.carry w i,!b) := by
  cases b <;> simp_all [Holds,val] <;> omega

theorem sat_carry (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w i a m : Nat) (hc : c w i ≤ 1) (hx : x i < 10) (hm : m < 10)
    (hs : c w (i+1) = (x i+m+c w i)/10) :
    Sat (val n t x o c) (carryLocal w i a m) := by
  intro C hC
  by_cases hz : a+m=9
  · rw [carryLocal,if_pos hz] at hC
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hC
    rcases hC with rfl | rfl
    · by_cases hi : x i=a
      · by_cases hb : c w i=0
        · have hout : c w (i+1)=0 := by omega
          exact ⟨neg (.carry w (i+1)),by simp [clausePair],by simp [Holds,val,neg,hout]⟩
        · have hb' : c w i ≠ false.toNat := hb
          exact ⟨(.carry w i,!false),by simp [clausePair],carry_literal n t x o c w i false hc hb'⟩
      · exact ⟨neg (.input i a),by simp [clausePair],not_selected_input n t x o c i a hi⟩
    · by_cases hi : x i=a
      · by_cases hb : c w i=1
        · have hout : c w (i+1)=1 := by omega
          exact ⟨pos (.carry w (i+1)),by simp [clausePair],by simp [Holds,val,pos,hout]⟩
        · have hb' : c w i ≠ true.toNat := hb
          exact ⟨(.carry w i,!true),by simp [clausePair],carry_literal n t x o c w i true hc hb'⟩
      · exact ⟨neg (.input i a),by simp [clausePair],not_selected_input n t x o c i a hi⟩
  · rw [carryLocal,if_neg hz] at hC
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hC
    subst C
    by_cases hi : x i=a
    · refine ⟨(.carry w (i+1),decide (10≤a+m)),by simp,?_⟩
      by_cases h : 10≤a+m
      · have hout : c w (i+1)=1 := by omega
        simp [Holds,val,h,hout]
      · have hout : c w (i+1)=0 := by omega
        simp [Holds,val,h,hout]
    · exact ⟨neg (.input i a),by simp,not_selected_input n t x o c i a hi⟩

theorem sat_forbid (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w i a m : Nat) (b : Bool) (hi : i<n) (hc : c w i ≤ 1)
    (hs : o w i = (x i+m+c w i)%10) :
    ClauseSat (val n t x o c) (forbidPresent w i a m b) := by
  by_cases hx : x i=a
  · by_cases hb : c w i=b.toNat
    · have he : (List.range n).any (fun j => o w j == (a+m+b.toNat)%10) = true :=
        List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [hs,hx,hb]⟩
      exact ⟨neg (.missing w ((a+m+b.toNat)%10)),by simp [forbidPresent],by simp [Holds,val,neg,he]⟩
    · exact ⟨(.carry w i,!b),by simp [forbidPresent,clausePair],carry_literal n t x o c w i b hc hb⟩
  · exact ⟨neg (.input i a),by simp [forbidPresent,clausePair],not_selected_input n t x o c i a hx⟩

def fails (n w l : Nat) (r0 r1 : List Nat) : CNF :=
  [[neg (.choose l),pos (.carry w n)] ++ r0.map (fun d => pos (.missing w d)),
   [neg (.choose l),neg (.carry w n)] ++ r1.map (fun d => pos (.missing w d))]
def firstCarry (w l : Nat) (ci : Bool) : Clause := [neg (.choose l),(.carry w 0,ci)]
theorem sat_firstCarry (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w l : Nat) (ci : Bool) (h : t = l → c w 0 = ci.toNat) :
    ClauseSat (val n t x o c) (firstCarry w l ci) := by
  by_cases ht : t=l
  · exact ⟨(.carry w 0,ci),by simp [firstCarry],by cases ci <;> simp [Holds,val,h ht]⟩
  · exact ⟨neg (.choose l),by simp [firstCarry],by simp [Holds,val,neg,ht]⟩

theorem sat_fails (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w l : Nat) (r0 r1 : List Nat) (hc : c w n≤1)
    (hf : t=l → ∃ d ∈ (if c w n=0 then r0 else r1),∀ i<n,o w i≠d) :
    Sat (val n t x o c) (fails n w l r0 r1) := by
  intro C hC
  simp only [fails,List.mem_cons,List.not_mem_nil,or_false] at hC
  by_cases ht : t=l
  · obtain ⟨d,hd,hm⟩ := hf ht
    have hm' : Holds (val n t x o c) (pos (.missing w d)) := by
      simpa [Holds,val,pos,List.any_eq_false] using hm
    by_cases hc0 : c w n=0
    · rw [if_pos hc0] at hd
      rcases hC with rfl | rfl
      · exact ⟨pos (.missing w d),List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩),hm'⟩
      · exact ⟨neg (.carry w n),by simp,by simp [Holds,val,neg,hc0]⟩
    · have hc1 : c w n=1 := by omega
      rw [if_neg hc0] at hd
      rcases hC with rfl | rfl
      · exact ⟨pos (.carry w n),by simp,by simp [Holds,val,pos,hc1]⟩
      · exact ⟨pos (.missing w d),List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩),hm'⟩
  · rcases hC with rfl | rfl <;> exact ⟨neg (.choose l),by simp,by simp [Holds,val,neg,ht]⟩

/-- A common high-column addend word is used under every warm-prefix selector.
Only carry-at-zero and residual two masks depend on the selector. -/
structure Warm where
  carry : Bool
  r0 : List Nat
  r1 : List Nat
  deriving Inhabited

def reducedBody (n w : Nat) (A : List Nat) (m : Nat → Nat) (warm : List Warm) : CNF :=
  let D := (warm.flatMap fun p => p.r0++p.r1).eraseDups
  ((List.range warm.length).map fun l => firstCarry w l warm[l]!.carry) ++
  ((List.range n).flatMap fun i => A.flatMap fun a =>
    (if a+m i=9 then [] else carryLocal w i a (m i)) ++
    ([false,true] : List Bool).flatMap fun b =>
       (if a+m i=9 then [clausePair w i a b ++ [(.carry w (i+1),b)]] else []) ++
       (if (a+m i+b.toNat)%10 ∈ D then [forbidPresent w i a (m i) b] else [])) ++
  ((List.range warm.length).flatMap fun l => fails n w l warm[l]!.r0 warm[l]!.r1)

theorem sat_reduced_body (n t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w : Nat) (A : List Nat) (m : Nat → Nat) (warm : List Warm)
    (hc : ∀ i≤n,c w i≤1) (hx : ∀ i<n,x i<10) (hm : ∀ i<n,m i<10)
    (hout : ∀ i<n,o w i=(x i+m i+c w i)%10)
    (hcarry : ∀ i<n,c w (i+1)=(x i+m i+c w i)/10)
    (hinit : ∀ l<warm.length,t=l → c w 0=warm[l]!.carry.toNat)
    (hfail : ∀ l<warm.length,t=l →
     ∃ d ∈ (if c w n=0 then warm[l]!.r0 else warm[l]!.r1),∀ i<n,o w i≠d) :
    Sat (val n t x o c) (reducedBody n w A m warm) := by
  unfold reducedBody
  apply cat
  · apply cat
    · intro C hC
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hC
      exact sat_firstCarry n t x o c w l _ (hinit l (List.mem_range.mp hl))
    · apply gather
      intro i hi
      have hh := List.mem_range.mp hi
      apply gather
      intro a ha
      have carryProof := sat_carry n t x o c w i a (m i) (hc i (Nat.le_of_lt hh)) (hx i hh) (hm i hh) (hcarry i hh)
      apply cat
      · split
        · intro C hC; simp at hC
        · exact carryProof
      · apply gather
        intro b hb
        apply cat
        · intro C hC
          split at hC
          · rename_i hz
            have eq := List.mem_singleton.mp hC
            subst C
            apply carryProof
            cases b <;> simp [carryLocal,hz,pos,neg]
          · simp at hC
        · intro C hC
          split at hC
          · have eq := List.mem_singleton.mp hC
            subst C
            exact sat_forbid n t x o c w i a (m i) b hh (hc i (Nat.le_of_lt hh)) (hout i hh)
          · simp at hC
  · apply gather
    intro l hl
    exact sat_fails n t x o c w l _ _ (hc n (by omega)) (hfail l (List.mem_range.mp hl))

#print axioms sat_carry
#print axioms sat_forbid
#print axioms sat_reduced_body
open Lean Lean.Elab Lean.Elab.Command

def pairClauses : List Atom → CNF
  | [] => []
  | a::as => as.map (fun b => [neg a,neg b]) ++ pairClauses as
def hot (xs : List Atom) : CNF := xs.map pos :: pairClauses xs

theorem sat_hot (v : Atom → Bool) (xs : List Atom) (nd : xs.Nodup)
    (hit : ∃ a ∈ xs,v a=true)
    (unique : ∀ a∈xs,∀ b∈xs,v a=true → v b=true → a=b) : Sat v (hot xs) := by
  have hp (cs : List Atom) (nd' : cs.Nodup)
      (mem : ∀ a∈cs,a∈xs) : Sat v (pairClauses cs) := by
    induction cs with
    | nil => intro C hC; simp [pairClauses] at hC
    | cons a as ih =>
      have ndA := List.nodup_cons.mp nd'
      apply cat
      · intro C hC
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hC
        by_cases ha : v a=true
        · have hn : v b=false := by
            cases hv : v b
            · rfl
            · have he := unique a (mem _ (by simp)) b (mem _ (List.mem_cons_of_mem _ hb)) ha hv
              exact (ndA.1 (he ▸ hb)).elim
          exact ⟨neg b,by simp,hn⟩
        · exact ⟨neg a,by simp,by cases h : v a <;> simp_all [Holds,neg]⟩
      · exact ih ndA.2 (fun b hb => mem _ (List.mem_cons_of_mem _ hb))
  intro C hC
  simp only [hot,List.mem_cons] at hC
  rcases hC with rfl | hC
  · obtain ⟨a,ha,he⟩ := hit
    exact ⟨pos a,List.mem_map.mpr ⟨a,ha,rfl⟩,he⟩
  · exact hp xs nd (fun _ h => h) C hC

def letters : List Nat := [0,2,4,6,7,9]
def rOne : List Nat := [0,2,4,6,7,8]
def low : List Nat := [962740,47269,246790]
def panel : List Nat := [2637159480,8946721530,1043962857,5086239471,3025814697,4163725890]
def containsLow (s d : Nat) : Bool :=
  (List.range 6).any fun i => (s/10^i)%10==d
def warmFor (M : Nat) (l : Nat) : Warm :=
  let s := l+M%1000000
  ⟨decide (1000000≤s),letters.filter (fun d => !containsLow (s%1000000) d),
    rOne.filter (fun d => !containsLow (s%1000000) d)⟩
def warmAt (w : Nat) : List Warm := low.map (warmFor panel[w]!)
def mDigit (w i : Nat) : Nat := (panel[w]!/10^(6+i))%10

def form : CNF :=
  hot ((List.range 3).map Atom.choose) ++
  ((List.range 4).flatMap fun i => hot (letters.map (Atom.input i))) ++
  ((List.range 6).flatMap fun w => reducedBody 4 w letters (mDigit w) (warmAt w))

def schema : Array Atom :=
 (((List.range 3).map Atom.choose) ++ ((List.range 4).flatMap fun i => letters.map (Atom.input i)) ++
  ((List.range 6).flatMap fun w => ((List.range 5).map (Atom.carry w)) ++
    ((warmAt w).flatMap fun p => p.r0++p.r1).eraseDups.map (Atom.missing w))).toArray

def decode (i : Nat) : Atom := schema[i]?.getD (.choose 0)
def readLit : _root_.Sat.Literal → Lit
  | .pos i => pos (decode i)
  | .neg i => neg (decode i)
def readFmla (f : _root_.Sat.Fmla) : CNF := f.map (fun c => List.map readLit c)
def Lift (v : Atom → Bool) : _root_.Sat.Valuation := fun i => v (decode i)=true

theorem lit_sound (v : Atom → Bool) (l : _root_.Sat.Literal) :
    Holds v (readLit l) ↔ ¬ (Lift v).neg l := by
  cases l <;> simp [Holds,readLit,pos,neg,Lift,_root_.Sat.Valuation.neg]
theorem clause_sound (v : Atom → Bool)
    (c : _root_.Sat.Clause) (h : ClauseSat v (List.map readLit c)) :
    (Lift v).satisfies c := by
  induction c with
  | nil => rcases h with ⟨l,hl,_⟩; simp at hl
  | cons a as ih =>
    rcases h with ⟨l,hl,ht⟩
    change (Lift v).neg a → (Lift v).satisfies as
    intro ha
    simp only [List.map_cons,List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ((lit_sound v a).1 ht ha).elim
    · exact ih ⟨l,hl,ht⟩
theorem lift_sat (v : Atom → Bool) (f : _root_.Sat.Fmla) (h : Sat v (readFmla f)) :
    (Lift v).satisfies_fmla f :=
  ⟨fun c hc => clause_sound v c (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩

elab "compact_lrat " cnf:term:max ppSpace lrat:term:max : command => do
  Command.liftTermElabM do
    let cnf ← unsafe Lean.Elab.Term.evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe Lean.Elab.Term.evalTerm String (mkConst ``String) lrat
    let (_,ctx,_,proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf lrat `a292569CompactRaw
    addDecl <| Declaration.defnDecl {
      name := `A292569SATCompactLogic.sourceCNF
      levelParams := []
      type := mkConst ``_root_.Sat.Fmla
      value := ctx
      hints := ReducibilityHints.regular 0
      safety := DefinitionSafety.safe }
    addDecl <| Declaration.thmDecl {
      name := `A292569SATCompactLogic.refute
      levelParams := []
      type := mkApp2 (mkConst ``_root_.Sat.Fmla.proof)
        (mkConst `A292569SATCompactLogic.sourceCNF) (mkConst ``_root_.Sat.Clause.nil)
      value := proof }

compact_lrat (include_str "A292569SAT-triple-all-reduced.cnf") (include_str "A292569SAT-triple-all-reduced.lrat")

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem exact_input : readFmla sourceCNF = form := by rfl

theorem ruled_out (v : Atom → Bool) (h : Sat v form) : False :=
  refute _ (lift_sat v _ (by rw [exact_input]; exact h))

theorem no_failures (t : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (ht : t<3) (hx : ∀ i<4,x i∈letters)
    (hc : ∀ w<6,∀ i≤4,c w i≤1)
    (hout : ∀ w<6,∀ i<4,o w i=(x i+mDigit w i+c w i)%10)
    (hcarry : ∀ w<6,∀ i<4,c w (i+1)=(x i+mDigit w i+c w i)/10)
    (hinit : ∀ w<6,c w 0=(warmAt w)[t]!.carry.toNat)
    (hf : ∀ w<6,∃ d ∈ (if c w 4=0 then (warmAt w)[t]!.r0 else (warmAt w)[t]!.r1),∀ i<4,o w i≠d) :
    False := by
  apply ruled_out (val 4 t x o c)
  unfold form
  apply cat
  · apply cat
    · apply sat_hot
      · decide
      · exact ⟨.choose t,List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩,by simp [val]⟩
      · intro a ha b hb hv hv'
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
        simp [val] at hv hv'
        simp [← hv, ← hv']
    · apply gather
      intro i hi
      have hin := List.mem_range.mp hi
      apply sat_hot
      · apply List.Nodup.map
        · intro a b e; injection e
        · decide
      · exact ⟨.input i (x i),List.mem_map.mpr ⟨x i,hx i hin,rfl⟩,by simp [val]⟩
      · intro a ha b hb hv hv'
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
        simp [val] at hv hv'
        simp [← hv, ← hv']
  · apply gather
    intro w hw
    have hwb := List.mem_range.mp hw
    apply sat_reduced_body 4 t x o c w letters (mDigit w) (warmAt w) (hc w hwb)
    · intro i hi
      have h := hx i hi
      simp [letters] at h
      omega
    · intro i hi; unfold mDigit; omega
    · exact hout w hwb
    · exact hcarry w hwb
    · intro l _ he; subst l; exact hinit w hwb
    · intro l _ he; subst l; exact hf w hwb

#print axioms no_failures
end A292569SATCompactLogic

