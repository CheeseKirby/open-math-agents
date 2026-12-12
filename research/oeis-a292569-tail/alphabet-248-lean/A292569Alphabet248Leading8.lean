import A292569LocalColumns

namespace OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Leading8
open OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
open OMA.S_oeis_a292569

def A (x : Nat) : Prop := x=2 ∨ x=4 ∨ x=8
private def req (d : Nat) (t : Bool) (x : Nat) : Prop :=
  (A x ∨ x=d ∨ (t=true ∧ x=9)) ∧ x≠d+1 ∧ (t=true → x≠0)

private def targets : List (List Nat) := [[0,2,4,8],[1,4,8,9],[2,3,8,9],[2,4,5,8,9],[2,4,6,8,9],[2,4,7,9]]
private def outputs : List (List Nat) := [[64208,89420,20348,48320,28140],[31849,41890,14598,40918,18490],[32089,98320,39852,38920,49823],[82954,24859,85429,98452,28594,59842,28945],[26849,46298,42689,89426,98462,24986,48269],[72049,94720,74192,72459,74902]]
private def selectTarget (d : Nat) (t : Bool) : Nat :=
  ([0,3,1,1,0,3,2,2,0,3,3,3,4,4,5,5,0,0] : List Nat)[2*d+(if t then 1 else 0)]!

private theorem selector_bound (d : Nat) (t : Bool) (hd : d<9) : selectTarget d t < 6 := by
  interval_cases d <;> cases t <;> decide

private theorem dominance (d : Nat) (t : Bool) (x : Nat)
    (hd : d<9) (hx : x<10) (h : req d t x) : x ∈ targets[selectTarget d t]! := by
  interval_cases d <;> cases t <;> interval_cases x <;>
    first | decide | exact False.elim (by simpa [req,A] using h)

private def hit : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, n, x => decide (x = n%10) || hit k (n/10) x
private theorem hit_sound (k n x : Nat) : hit k n x = true ↔ pad k n x := by
  induction k generalizing n with
  | zero => simp [hit,pad]
  | succ k ih =>
    change ((decide (x = n % 10) || hit k (n / 10) x) = true) ↔
      (x = n % 10 ∨ pad k (n / 10) x)
    simp [ih]

/-- Choose the unused leading digit ≥2 and append the other unused digits.
Actual digit validity and both numerical bounds are checked, not trusted. -/
private def makeM (a y : Nat) : Nat :=
  let low := (100000+y-a) % 100000
  let unused := (List.range 10).filter (fun x => !(hit 5 low x))
  let lead := (unused.find? (fun x => decide (2 ≤ x))).getD 0
  let high := (lead :: unused.erase lead).foldl (fun n x => 10*n+x) 0
  high*100000+low

private def pd (n : Nat) : Bool :=
  (List.range 10).all fun x => decide (x ∈ Nat.digits 10 n)
private def pass (a j y : Nat) : Bool :=
  let m := makeM a y
  decide (2000000000 ≤ m ∧ m < 10^10) && pd m &&
    targets[j]!.all (hit 5 (a+m))
private def test (a : Nat) : Bool :=
  (List.range 6).all fun j => outputs[j]!.any (pass a j)
def suffixes : Nat → Nat → List Nat
  | 0, a => [a]
  | k+1,a => [2,4,8].flatMap fun x => suffixes k (10*a+x)
private theorem join_cover (k a : Nat)
    (h2 : (suffixes k (10*a+2)).all test = true)
    (h4 : (suffixes k (10*a+4)).all test = true)
    (h8 : (suffixes k (10*a+8)).all test = true) :
    (suffixes (k+1) a).all test = true := by
  rw [suffixes]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.all_append,
    h2,h4,h8,Bool.and_self]
private theorem part0 : (suffixes 3 22).all test = true := by decide
private theorem part1 : (suffixes 3 24).all test = true := by decide
private theorem part2 : (suffixes 3 28).all test = true := by decide
private theorem part3 : (suffixes 3 42).all test = true := by decide
private theorem part4 : (suffixes 3 44).all test = true := by decide
private theorem part5 : (suffixes 3 48).all test = true := by decide
private theorem part6 : (suffixes 3 82).all test = true := by decide
private theorem part7 : (suffixes 3 84).all test = true := by decide
private theorem part8 : (suffixes 3 88).all test = true := by decide
private theorem branch0 : (suffixes 4 2).all test = true := join_cover 3 _ part0 part1 part2
private theorem branch1 : (suffixes 4 4).all test = true := join_cover 3 _ part3 part4 part5
private theorem branch2 : (suffixes 4 8).all test = true := join_cover 3 _ part6 part7 part8
private theorem coverAll : (suffixes 5 0).all test = true := join_cover 4 0 branch0 branch1 branch2

theorem alphabet248_high8_h2 (a q : Nat) (ha : a ∈ suffixes 5 0)
    (hq : 80000 ≤ q) (hq' : q < 90000)
    (support : ∀ x < 10, pad 10 (a+100000*q) x → A x) :
    let r := a+100000*q
    ∀ d < 9, ∀ t : Bool, (t = false ∨ ¬ pad 10 r 9) →
      ∃ m < 10^10, Pandigital m ∧ ∀ x < 10,
        if r+m < 10^10 then
          pad 10 r x → (pad 10 r 9 ∨ x ≠ (if t then 9 else d)) → pad 10 (r+m) x
        else (pad 10 r x ∨ x = d ∨ (t = true ∧ x = 9)) →
          x ≠ d+1 → (t = true → x ≠ 0) → pad 10 (r+m-10^10) x := by
  intro r d hd t ht
  have hb := List.all_eq_true.mp (List.all_eq_true.mp coverAll a ha) (selectTarget d t)
    (List.mem_range.mpr (selector_bound d t hd))
  obtain ⟨y, _, h⟩ := List.any_eq_true.mp hb
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  let m := makeM a y
  have pdm : Pandigital m := by
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x (List.mem_range.mpr hx))
  have carry : ¬ a+10^5*q+m < 10^10 := by
    have lo : 2000000000 ≤ m := h.1.1.1
    norm_num at *
    omega
  apply h2_from_low_prefix (k := 5) (M := m) (A := A) (by decide) h.1.1.2 pdm support
  intro x hx hh
  rw [if_neg carry] at hh
  exact (hit_sound _ _ _).mp (List.all_eq_true.mp h.2 x (dominance d t x hd hx hh))

#print axioms alphabet248_high8_h2
end OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Leading8
