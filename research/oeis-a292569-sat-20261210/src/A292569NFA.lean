import Mathlib

namespace A292569NFA

structure St where
  used : Finset ℕ
  carry : ℕ
  missing : Finset ℕ
  deriving DecidableEq

def step (a b : ℕ) (s : St) : St :=
  { used := insert b s.used
    carry := (a+b+s.carry)/10
    missing := s.missing.erase ((a+b+s.carry)%10) }

def legal (top : Bool) (s : St) (b : ℕ) : Prop :=
  b < 10 ∧ b ∉ s.used ∧ (top = true → b ≠ 0)

instance (top : Bool) (s : St) (b : ℕ) : Decidable (legal top s b) := by
  unfold legal; infer_instance

def allowed (top : Bool) (s : St) : List ℕ :=
  (List.range 10).filter fun b => decide (legal top s b)

theorem mem_allowed (top : Bool) (s : St) (b : ℕ) :
    b ∈ allowed top s ↔ legal top s b := by
  simp only [allowed,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def move (top : Bool) (a : ℕ) (s : St) : List St :=
  (allowed top s).map fun b => step a b s

def moves (top : Bool) (a : ℕ) (states : List St) : List St :=
  states.flatMap (move top a)

def Better (p q : St) : Prop :=
  p.used = q.used ∧ p.carry = q.carry ∧ p.missing ⊆ q.missing

instance (p q : St) : Decidable (Better p q) := by unfold Better; infer_instance

theorem better_refl (p : St) : Better p p := ⟨rfl,rfl,Finset.Subset.rfl⟩

theorem better_trans {p q r : St} (h : Better p q) (j : Better q r) : Better p r :=
  ⟨h.1.trans j.1,h.2.1.trans j.2.1,h.2.2.trans j.2.2⟩

def Simulates (X Y : List St) : Prop :=
  ∀ q ∈ Y, ∃ p ∈ X, Better p q

theorem sim_refl (X : List St) : Simulates X X :=
  fun q h => ⟨q,h,better_refl q⟩

theorem sim_trans {X Y Z : List St} (h : Simulates X Y) (k : Simulates Y Z) :
    Simulates X Z := by
  intro q hq
  obtain ⟨p,hp,hpq⟩ := k q hq
  obtain ⟨s,hs,hsp⟩ := h p hp
  exact ⟨s,hs,better_trans hsp hpq⟩

theorem sim_of_subset {X Y : List St} (h : Y ⊆ X) : Simulates X Y :=
  fun q hq => ⟨q,h hq,better_refl q⟩

theorem step_better (a b : ℕ) {p q : St} (h : Better p q) :
    Better (step a b p) (step a b q) := by
  refine ⟨by simp [step,h.1],by simp [step,h.2.1],?_⟩
  have he := h.2.1
  intro x hx
  simp only [step,Finset.mem_erase,he] at hx ⊢
  exact ⟨hx.1,h.2.2 hx.2⟩

theorem moves_sim (top : Bool) (a : ℕ) {X Y : List St} (h : Simulates X Y) :
    Simulates (moves top a X) (moves top a Y) := by
  intro q hq
  obtain ⟨q0,hq0,hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hq
  obtain ⟨p,hp,he⟩ := h q0 hq0
  have hleg : legal top p b := by
    have hl := (mem_allowed top q0 b).1 hb
    simpa [legal,he.1] using hl
  exact ⟨step a b p,List.mem_flatMap.2
    ⟨p,hp,List.mem_map.2 ⟨b,(mem_allowed top p b).2 hleg,rfl⟩⟩,
    step_better a b he⟩

def insertMin (p : St) (xs : List St) : List St :=
  if xs.any (fun q => decide (Better q p)) then xs
  else p :: xs.filter (fun q => decide (¬ Better p q))

theorem insertMin_subset (p : St) (xs : List St) : insertMin p xs ⊆ p::xs := by
  intro q hq
  unfold insertMin at hq
  split at hq
  · exact List.mem_cons_of_mem _ hq
  · rcases List.mem_cons.1 hq with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.1 h).1

theorem insertMin_sim (p : St) (xs : List St) : Simulates (insertMin p xs) (p::xs) := by
  intro q hq
  unfold insertMin
  split
  · rename_i HH
    rcases List.mem_cons.1 hq with rfl | h
    · obtain ⟨x,hx,hb⟩ := List.any_eq_true.1 HH
      exact ⟨x,hx,of_decide_eq_true hb⟩
    · exact ⟨q,h,better_refl q⟩
  · rcases List.mem_cons.1 hq with rfl | h
    · exact ⟨q,List.mem_cons_self,better_refl q⟩
    · by_cases hb : Better p q
      · exact ⟨p,List.mem_cons_self,hb⟩
      · exact ⟨q,List.mem_cons_of_mem _ (List.mem_filter.2 ⟨h,decide_eq_true hb⟩),better_refl q⟩

def prune : List St → List St
  | [] => []
  | p::ps => insertMin p (prune ps)

theorem prune_subset (xs : List St) : prune xs ⊆ xs := by
  induction xs with
  | nil => simp [prune]
  | cons p ps ih =>
    intro q hq
    rcases List.mem_cons.1 (insertMin_subset p (prune ps) hq) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem prune_sim (xs : List St) : Simulates (prune xs) xs := by
  induction xs with
  | nil => exact sim_refl _
  | cons p ps ih =>
    apply sim_trans (insertMin_sim p (prune ps))
    intro q hq
    rcases List.mem_cons.1 hq with rfl | h
    · exact ⟨q,List.mem_cons_self,better_refl q⟩
    · obtain ⟨w,hw,hb⟩ := ih q h
      exact ⟨w,List.mem_cons_of_mem _ hw,hb⟩

def run (usePruning : Bool) : List ℕ → List St → List St
  | [], xs => xs
  | a::inp, xs =>
    let ys := moves inp.isEmpty a xs
    run usePruning inp (if usePruning then prune ys else ys)

/-- Relative simulation is preserved through every suffix, including the
same separately guarded highest step. -/
theorem run_sim (inp : List ℕ) {X Y : List St} (h : Simulates X Y)
    (left right : Bool) :
    Simulates (run left inp X) (run right inp Y) := by
  induction inp generalizing X Y with
  | nil => exact h
  | cons a inp ih =>
    simp only [run]
    apply ih
    have hm := moves_sim inp.isEmpty a h
    cases left <;> cases right
    · exact hm
    · exact sim_trans hm (sim_of_subset (prune_subset _))
    · exact sim_trans (prune_sim _) hm
    · exact sim_trans (sim_trans (prune_sim _) hm) (sim_of_subset (prune_subset _))

def Accept (R0 R1 : Finset ℕ) (s : St) : Prop :=
  s.used = Finset.range 10 ∧
  (if s.carry = 0 then R0 else R1) ∩ s.missing = ∅

theorem accept_better (R0 R1 : Finset ℕ) {p q : St}
    (hb : Better p q) (h : Accept R0 R1 q) : Accept R0 R1 p := by
  unfold Accept at *
  refine ⟨hb.1.trans h.1,?_⟩
  rw [hb.2.1]
  apply Finset.eq_empty_iff_forall_notMem.2
  intro x hx
  have km := Finset.mem_inter.1 hx
  have he := Finset.mem_inter.2 ⟨km.1,hb.2.2 km.2⟩
  rw [h.2] at he
  exact Finset.notMem_empty x he

/-- Pruning by inclusion of *missing* masks preserves existence of a
witness for either actual final carry, not only one preselected carry. -/
theorem prune_exact (R0 R1 : Finset ℕ) (inp : List ℕ) (xs : List St) :
    (∃ s ∈ run true inp xs, Accept R0 R1 s) ↔
    (∃ s ∈ run false inp xs, Accept R0 R1 s) := by
  constructor <;> rintro ⟨s,hs,ha⟩
  · obtain ⟨t,ht,hb⟩ := run_sim inp (sim_refl xs) false true s hs
    exact ⟨t,ht,accept_better R0 R1 hb ha⟩
  · obtain ⟨t,ht,hb⟩ := run_sim inp (sim_refl xs) true false s hs
    exact ⟨t,ht,accept_better R0 R1 hb ha⟩

theorem accepting_mono (R0 R1 : Finset ℕ) (inp : List ℕ) {X Y : List St}
    (h : Simulates X Y) (left right : Bool)
    (hy : ∃ s ∈ run right inp Y, Accept R0 R1 s) :
    ∃ s ∈ run left inp X, Accept R0 R1 s := by
  obtain ⟨s,hs,ha⟩ := hy
  obtain ⟨t,ht,hb⟩ := run_sim inp h left right s hs
  exact ⟨t,ht,accept_better R0 R1 hb ha⟩

/-- A previously closed weaker residual table closes every allowed suffix
from a stronger table; allowed may encode a remaining input alphabet/mask. -/
theorem uniform_mono (R0 R1 : Finset ℕ) (allowedInputs : List ℕ → Prop)
    {X Y : List St} (h : Simulates X Y)
    (hy : ∀ inp, allowedInputs inp → ∃ s ∈ run true inp Y, Accept R0 R1 s) :
    ∀ inp, allowedInputs inp → ∃ s ∈ run true inp X, Accept R0 R1 s :=
  fun inp hi => accepting_mono R0 R1 inp h true true (hy inp hi)

#print axioms prune_exact
#print axioms uniform_mono
end A292569NFA

