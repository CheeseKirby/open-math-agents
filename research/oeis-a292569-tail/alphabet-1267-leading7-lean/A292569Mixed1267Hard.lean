import A292569LocalColumns

namespace OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Mixed1267
open OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
open OMA.S_oeis_a292569

private def D : List Nat := [1,2,6,7]
private def targets : List (List Nat) := [[0,2,6,7],[1,2,3,6,7,9],[1,2,4,6,7,9],[1,2,5,7,9],[1,2,6,7,8]]
private def sel (d : Nat) (t : Bool) : Nat :=
  ([0,1,1,1,1,1,1,1,2,2,3,3,1,1,1,1,4,4] : List Nat)[2*d+(if t then 1 else 0)]!
private def req (d : Nat) (t : Bool) (x : Nat) : Prop :=
  (x∈D ∨ x=d ∨ (t=true ∧ x=9)) ∧ x≠d+1 ∧ (t=true → x≠0)
private theorem sel_bound (d : Nat) (t : Bool) (hd : d<9) : sel d t < 5 := by
  interval_cases d <;> cases t <;> decide
private theorem dom (d : Nat) (t : Bool) (x : Nat)
    (hd : d<9) (hx : x<10) (h : req d t x) : x∈targets[sel d t]! := by
  interval_cases d <;> cases t <;> interval_cases x <;>
    first | decide | exact False.elim (by simpa [req,D] using h)
private def hit : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | k+1,n,x => decide (x=n%10) || hit k (n/10) x
private theorem hit_eq (k n x : Nat) : hit k n x = true ↔ pad k n x := by
  induction k generalizing n with
  | zero => simp [hit,pad]
  | succ k ih =>
    change ((decide (x=n%10) || hit k (n/10) x)=true) ↔
      (x=n%10 ∨ pad k (n/10) x)
    simp [ih]

private def suffix (z : Nat) : Nat := 1000000*z+611111
private def fix (z j : Nat) : Nat :=
  if j = 2 then
    if z=1 then 4790213568 else
    if z=2 then 7892301456 else
    if z=6 then 6270491358 else 1273408956
  else ([4678012359,4789301256,0,3579201468,4789201356] : List Nat)[j]!

private def check (z j : Nat) : Bool :=
  let m := fix z j
  let a := suffix z
  decide (m < 10^10) &&
    ((List.range 10).all fun x => decide (x ∈ Nat.digits 10 m)) &&
    ((decide (m < 2000000000) && D.all (hit 7 (a+m))) ||
     (decide (3000000000 ≤ m) && targets[j]!.all (hit 7 (a+m))))
private theorem pass (z j : Nat) (hz : z∈D) (hj : j<5) : check z j = true := by
  simp only [D,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> interval_cases j <;> decide

/-- All nine pivots and both tails, as in official H2, for the hard suffix
611111 under leading 7 and the alphabet {1,2,6,7}. -/
theorem mixed1267_hard_h2 (z q : Nat)
    (hz : z∈([1,2,6,7] : List Nat)) (hq : 700 ≤ q) (hq' : q<800)
    (support : ∀ x<10, pad 10 (1000000*z+611111+10000000*q) x →
      x∈([1,2,6,7] : List Nat)) :
    let r := 1000000*z+611111+10000000*q
    ∀ d<9, ∀ t : Bool, (t=false ∨ ¬pad 10 r 9) →
      ∃ m<10^10, Pandigital m ∧ ∀ x<10,
        if r+m<10^10 then
          pad 10 r x → (pad 10 r 9 ∨ x≠(if t then 9 else d)) → pad 10 (r+m) x
        else (pad 10 r x ∨ x=d ∨ (t=true ∧ x=9)) →
          x≠d+1 → (t=true → x≠0) → pad 10 (r+m-10^10) x := by
  intro r d hd t _
  let j := sel d t
  let m := fix z j
  have p := pass z j hz (sel_bound d t hd)
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at p
  have hm : m<10^10 := p.1.1
  have hp : Pandigital m := by
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp p.1.2 x (List.mem_range.mpr hx))
  have sf : ∀ x<10, pad 10 (suffix z+10^7*q) x → x∈D := support
  have sz : suffix z<10000000 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  apply h2_from_low_prefix (k := 7) (M := m) (A := fun x => x∈D)
    (by decide) hm hp sf
  intro x hx need
  rcases p.2 with lo | hi
  · have hc : suffix z+10^7*q+m<10^10 := by
      have hb : m<2000000000 := lo.1
      norm_num at *
      omega
    rw [if_pos hc] at need
    exact (hit_eq _ _ _).mp (List.all_eq_true.mp lo.2 x need)
  · have hc : ¬suffix z+10^7*q+m<10^10 := by
      have hb : 3000000000 ≤ m := hi.1
      norm_num at *
      omega
    rw [if_neg hc] at need
    exact (hit_eq _ _ _).mp (List.all_eq_true.mp hi.2 x (dom d t x hd hx need))

#print axioms mixed1267_hard_h2
end OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Mixed1267
