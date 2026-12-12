import OMAReductions.R_oeis_a292569_R1_H2_R1
namespace OMA.R_oeis_a292569_R1_H2_R1
open OMA.S_oeis_a292569

private def pad : Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ : Nat => Nat → Nat → Prop)
    (fun _ _ => False) (fun _ ih r x => x = r % 10 ∨ ih (r / 10) x)
private def hit : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k+1, r, x => decide (x = r % 10) || hit k (r / 10) x
private theorem hit_eq (k r x : Nat) : hit k r x = true ↔ pad k r x := by
  induction k generalizing r with
  | zero => simp [hit,pad]
  | succ k ih =>
    change ((decide (x = r % 10) || hit k (r / 10) x) = true) ↔
      (x = r % 10 ∨ pad k (r / 10) x)
    simp [ih]
private def pd (n : Nat) : Bool := (List.range 10).all fun x => decide (x ∈ Nat.digits 10 n)
private def rule (r m d : Nat) (t : Bool) (x : Nat) : Bool :=
  if r+m < 10^10 then
    decide (hit 10 r x = true →
      (hit 10 r 9 = true ∨ x ≠ (if t then 9 else d)) →
      hit 10 (r+m) x = true)
  else decide ((hit 10 r x = true ∨ x = d ∨ (t = true ∧ x = 9)) →
      x ≠ d+1 → (t = true → x ≠ 0) → hit 10 (r+m-10^10) x = true)
private def pass (r m d : Nat) (t : Bool) : Bool :=
  decide (m < 10^10) && pd m && (List.range 10).all (rule r m d t)
private def panel : List Nat :=
  [3640759821,9583067124,9876152034,1023459768,8079235614,
   3701295864,3549812076,1746023859,1064392587,1026347895,
   1298675430,2306598417,7801395426,4381097256,1986450237]
private def test (r : Nat) : Bool :=
  (List.range 9).all fun d =>
    panel.any (fun m => pass r m d false) &&
    panel.any (fun m => pass r m d true)
private def words : Nat → Nat → List Nat
  | 0, r => [r]
  | k+1, r => [2,4,8].flatMap fun x => words k (10*r+x)

-- Use 27 separate checks of 27 rows each (3 fixed tail digits, 3 variable).
private theorem part0 : (words 3 8848222).all test = true := by decide
private theorem part1 : (words 3 8848224).all test = true := by decide
private theorem part2 : (words 3 8848228).all test = true := by decide
private theorem part3 : (words 3 8848242).all test = true := by decide
private theorem part4 : (words 3 8848244).all test = true := by decide
private theorem part5 : (words 3 8848248).all test = true := by decide
private theorem part6 : (words 3 8848282).all test = true := by decide
private theorem part7 : (words 3 8848284).all test = true := by decide
private theorem part8 : (words 3 8848288).all test = true := by decide
private theorem part9 : (words 3 8848422).all test = true := by decide
private theorem part10 : (words 3 8848424).all test = true := by decide
private theorem part11 : (words 3 8848428).all test = true := by decide
private theorem part12 : (words 3 8848442).all test = true := by decide
private theorem part13 : (words 3 8848444).all test = true := by decide
private theorem part14 : (words 3 8848448).all test = true := by decide
private theorem part15 : (words 3 8848482).all test = true := by decide
private theorem part16 : (words 3 8848484).all test = true := by decide
private theorem part17 : (words 3 8848488).all test = true := by decide
private theorem part18 : (words 3 8848822).all test = true := by decide
private theorem part19 : (words 3 8848824).all test = true := by decide
private theorem part20 : (words 3 8848828).all test = true := by decide
private theorem part21 : (words 3 8848842).all test = true := by decide
private theorem part22 : (words 3 8848844).all test = true := by decide
private theorem part23 : (words 3 8848848).all test = true := by decide
private theorem part24 : (words 3 8848882).all test = true := by decide
private theorem part25 : (words 3 8848884).all test = true := by decide
private theorem part26 : (words 3 8848888).all test = true := by decide
private theorem append_step (k r : Nat)
    (h2 : (words k (10*r+2)).all test = true)
    (h4 : (words k (10*r+4)).all test = true)
    (h8 : (words k (10*r+8)).all test = true) :
    (words (k+1) r).all test = true := by
  rw [words]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_append,
    h2, h4, h8, Bool.and_self]

private theorem node0 : (words 4 884822).all test = true :=
  append_step 3 _ part0 part1 part2
private theorem node1 : (words 4 884824).all test = true :=
  append_step 3 _ part3 part4 part5
private theorem node2 : (words 4 884828).all test = true :=
  append_step 3 _ part6 part7 part8
private theorem node3 : (words 4 884842).all test = true :=
  append_step 3 _ part9 part10 part11
private theorem node4 : (words 4 884844).all test = true :=
  append_step 3 _ part12 part13 part14
private theorem node5 : (words 4 884848).all test = true :=
  append_step 3 _ part15 part16 part17
private theorem node6 : (words 4 884882).all test = true :=
  append_step 3 _ part18 part19 part20
private theorem node7 : (words 4 884884).all test = true :=
  append_step 3 _ part21 part22 part23
private theorem node8 : (words 4 884888).all test = true :=
  append_step 3 _ part24 part25 part26
private theorem root0 : (words 5 88482).all test = true :=
  append_step 4 _ node0 node1 node2
private theorem root1 : (words 5 88484).all test = true :=
  append_step 4 _ node3 node4 node5
private theorem root2 : (words 5 88488).all test = true :=
  append_step 4 _ node6 node7 node8
private theorem coverage : (words 6 8848).all test = true := append_step 5 _ root0 root1 root2

theorem leading8848_h2 (r : Nat) (hr : r ∈ words 6 8848) :
    ∀ d < 9, ∀ t : Bool, (t = false ∨ ¬ pad 10 r 9) →
      ∃ M < 10^10, Pandigital M ∧
      ∀ x < 10, if r+M < 10^10 then
       pad 10 r x → (pad 10 r 9 ∨ x ≠ (if t then 9 else d)) → pad 10 (r+M) x
      else (pad 10 r x ∨ x = d ∨ (t = true ∧ x = 9)) →
        x ≠ d+1 → (t = true → x ≠ 0) → pad 10 (r+M-10^10) x := by
  intro d hd t _
  have h := List.all_eq_true.mp (List.all_eq_true.mp coverage r hr) d (List.mem_range.mpr hd)
  simp only [Bool.and_eq_true] at h
  have hm : panel.any (fun m => pass r m d t) = true := by
    cases t
    · exact h.1
    · exact h.2
  obtain ⟨M, _, hM⟩ := List.any_eq_true.mp hm
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at hM
  refine ⟨M,hM.1.1,?_,?_⟩
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hM.1.2 x (List.mem_range.mpr hx))
  · intro x hx
    have q := List.all_eq_true.mp hM.2 x (List.mem_range.mpr hx)
    by_cases hc : r+M < 10^10
    · simpa only [rule, if_pos hc, decide_eq_true_eq, hit_eq] using q
    · simpa only [rule, if_neg hc, decide_eq_true_eq, hit_eq] using q

#print axioms leading8848_h2
end OMA.R_oeis_a292569_R1_H2_R1
