import A292569LocalColumns
namespace OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.GenericPilot
open OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
open OMA.S_oeis_a292569

def words (D : List Nat) : Nat → Nat → List Nat
  | 0,a => [a]
  | k+1,a => D.flatMap fun x => words D k (10*a+x)

theorem column (i k n : Nat) (hi : i<k) :
    pad k n ((n/10^i)%10) := by
  induction i generalizing k n with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact Or.inl (by simp)
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have w := ih k (n/10) (by omega)
      change (n/10^(i+1))%10=n%10 ∨ pad k (n/10) ((n/10^(i+1))%10)
      exact Or.inr (by simpa [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm] using w)

theorem word_mem (D : List Nat) (k base n : Nat) (hn : n<10^k)
    (support : ∀ x<10, pad k n x → x∈D) :
    10^k*base+n ∈ words D k base := by
  induction k generalizing base n with
  | zero =>
    have ez : n=0 := by simpa using hn
    simp [words,ez]
  | succ k ih =>
    let d := n/10^k
    let r := n%10^k
    have h10 : d<10 := by
      dsimp [d]
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:Nat)^k)).2
      simpa [pow_succ,Nat.mul_comm] using hn
    have hd : d∈D := by
      have w := column k (k+1) n (by omega)
      change pad (k+1) n (d%10) at w
      rw [Nat.mod_eq_of_lt h10] at w
      exact support d h10 w
    have hR : r<10^k := Nat.mod_lt _ (by positivity)
    have he : r+10^k*d=n := Nat.mod_add_div n (10^k)
    have hr : ∀ x<10, pad k r x → x∈D := by
      intro x hx h
      apply support x hx
      apply pad_extend (by omega : k≤k+1)
      rw [← he,pad_add_power]
      exact h
    have w := ih (10*base+d) r hR hr
    rw [words]
    apply List.mem_flatMap.mpr
    refine ⟨d,hd,?_⟩
    convert w using 1
    calc
      10^(k+1)*base+n = 10^(k+1)*base+(r+10^k*d) :=
        congrArg (fun x => 10^(k+1)*base+x) he.symm
      _ = 10^k*(10*base+d)+r := by rw [pow_succ]; ring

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

def makeM (k lo hi a y : Nat) : Nat :=
  let low := (10^k+y-a)%10^k
  let unused := (List.range 10).filter (fun x => !(hit k low x))
  let lead := (unused.find? (fun x => decide (lo≤x ∧ x≤hi))).getD 0
  let top := (lead :: unused.erase lead).foldl (fun n x => 10*n+x) 0
  top*10^k+low
def pass (k lo hi a : Nat) (T : List Nat) (y : Nat) : Bool :=
  let m := makeM k lo hi a y
  decide (lo * 10^9 ≤ m ∧ m < (hi+1)*10^9) &&
    ((List.range 10).all fun x => decide (x ∈ Nat.digits 10 m)) &&
    T.all (hit k (a+m))
theorem witnessed {k lo hi a : Nat} {T Y : List Nat} (h : Y.any (pass k lo hi a T) = true) :
    ∃ m, lo * 10^9 ≤ m ∧ m < (hi+1)*10^9 ∧ Pandigital m ∧
      ∀ x∈T, pad k (a+m) x := by
  obtain ⟨y,_,hy⟩ := List.any_eq_true.mp h
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at hy
  refine ⟨makeM k lo hi a y, hy.1.1.1,hy.1.1.2,?_,?_⟩
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hy.1.2 x (List.mem_range.mpr hx))
  · intro x hx
    exact (hit_eq _ _ _).mp (List.all_eq_true.mp hy.2 x hx)

private def D : List Nat := [0,1,9]
private def short (a : Nat) : Bool := [9051,1490,914,9140].any (pass 4 1 7 a D)
private def targets : List (List Nat) := [[0,1,2,9],[0,1,3,9],[0,1,4,9],[0,1,5,9],[0,1,6,9],[0,1,7,9],[0,1,8]]
private def outputs : List (List Nat) := [[29015,90162,5912,12590,10629,6291,5921,1290],[90153,39061,93610,16093,5391,19030],[90164,14905,91470,59014,9147,3914],[90551,55901,59013,56109,3915,159],[90164,16904,65091,3916,69150,2619],[4971,71509,7149,47091,50917,1079],[15480,40861,1558,5581,2158]]
private def long (a : Nat) : Bool :=
  (List.range 7).all fun j => outputs[j]!.any (pass 5 1 9 a targets[j]!)
private def req (d : Nat) (t : Bool) (x : Nat) : Prop :=
  (x∈D ∨ x=d ∨ (t=true ∧ x=9)) ∧ x≠d+1 ∧ (t=true → x≠0)
private def sel (d : Nat) (t : Bool) : Nat :=
  ([0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6] : List Nat)[2*d+(if t then 1 else 0)]!
private theorem sel_bound (d : Nat) (t : Bool) (hd : d<9) : sel d t < 7 := by
  interval_cases d <;> cases t <;> decide
private theorem dom (d : Nat) (t : Bool) (x : Nat)
    (hd : d<9) (hx : x<10) (h : req d t x) : x∈targets[sel d t]! := by
  interval_cases d <;> cases t <;> interval_cases x <;>
    first | decide | exact False.elim (by simpa [req,D] using h)
private theorem join3 (f : Nat→Bool) (k a : Nat)
    (h0 : (words D k (10*a)).all f = true)
    (h1 : (words D k (10*a+1)).all f = true)
    (h9 : (words D k (10*a+9)).all f = true) :
    (words D (k+1) a).all f = true := by
  rw [words,D]
  simp only [D] at h0 h1 h9
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.all_append,
    Nat.add_zero,h0,h1,h9,Bool.and_self]
private theorem ls0 : (words D 3 0).all short = true := by decide
private theorem ls1 : (words D 3 1).all short = true := by decide
private theorem ls2 : (words D 3 9).all short = true := by decide
private theorem shortAll : (words D 4 0).all short = true := join3 short 3 0 ls0 ls1 ls2
private theorem hs0 : (words D 3 0).all long = true := by decide
private theorem hs1 : (words D 3 1).all long = true := by decide
private theorem hs2 : (words D 3 9).all long = true := by decide
private theorem hs3 : (words D 3 10).all long = true := by decide
private theorem hs4 : (words D 3 11).all long = true := by decide
private theorem hs5 : (words D 3 19).all long = true := by decide
private theorem hs6 : (words D 3 90).all long = true := by decide
private theorem hs7 : (words D 3 91).all long = true := by decide
private theorem hs8 : (words D 3 99).all long = true := by decide
private theorem hb0 : (words D 4 0).all long = true := join3 long 3 _ hs0 hs1 hs2
private theorem hb1 : (words D 4 1).all long = true := join3 long 3 _ hs3 hs4 hs5
private theorem hb2 : (words D 4 9).all long = true := join3 long 3 _ hs6 hs7 hs8
private theorem longAll : (words D 5 0).all long = true := join3 long 4 0 hb0 hb1 hb2

private theorem split (n k : Nat) (hk : k≤10)
    (support : ∀ x<10, pad 10 n x → x∈D) :
    n%10^k ∈ words D k 0 := by
  have he := Nat.mod_add_div n (10^k)
  have hR : ∀ x<10, pad k (n%10^k) x → x∈D := by
    intro x hx ho
    apply support x hx
    apply pad_extend hk
    rw [← he,pad_add_power]
    exact ho
  simpa using word_mem D k 0 (n%10^k) (Nat.mod_lt _ (by positivity)) hR

theorem alphabet019_h2 (n : Nat) (hn : n<10^10)
    (support : ∀ x<10, pad 10 n x → x∈([0,1,9] : List Nat)) :
    ∀ d<9, ∀ t : Bool, (t=false ∨ ¬ pad 10 n 9) →
      ∃ m<10^10, Pandigital m ∧ ∀ x<10,
        if n+m<10^10 then
          pad 10 n x → (pad 10 n 9 ∨ x≠(if t then 9 else d)) → pad 10 (n+m) x
        else (pad 10 n x ∨ x=d ∨ (t=true ∧ x=9)) →
          x≠d+1 → (t=true → x≠0) → pad 10 (n+m-10^10) x := by
  intro d hd t _
  by_cases h : n<2000000000
  · let a := n%10^4
    let q := n/10^4
    have e : a+10^4*q=n := Nat.mod_add_div n (10^4)
    have p := List.all_eq_true.mp shortAll a (split n 4 (by decide) support)
    obtain ⟨m, hlo, hhi, hp, hc⟩ := witnessed p
    have carry : a+10^4*q+m<10^10 := by rw [e]; norm_num at *; omega
    have fs : ∀ x<10, pad 10 (a+10^4*q) x → x∈D := by rw [e]; exact support
    have endp := h2_from_low_prefix (k := 4) (M := m) (A := fun x => x∈D)
      (by decide) (by norm_num at *; omega) hp fs (d := d) (t := t) (by
        intro x hx hh
        rw [if_pos carry] at hh
        exact hc x hh)
    simpa only [e] using endp
  · have htop : n/10^9 < 10 := by norm_num at *; omega
    have htopM : n/10^9 ∈ D := by
      have w := support _ (Nat.mod_lt _ (by decide)) (column 9 10 n (by decide))
      rw [Nat.mod_eq_of_lt htop] at w
      exact w
    have hn9 : 9000000000≤n := by
      simp only [D,List.mem_cons,List.not_mem_nil,or_false] at htopM
      norm_num at *
      rcases htopM with e | e | e <;> omega
    let a := n%10^5
    let q := n/10^5
    have e : a+10^5*q=n := Nat.mod_add_div n (10^5)
    have p := List.all_eq_true.mp longAll a (split n 5 (by decide) support)
    have b := List.all_eq_true.mp p (sel d t) (List.mem_range.mpr (sel_bound d t hd))
    obtain ⟨m,hlo,hhi,hp,hc⟩ := witnessed b
    have carry : ¬ a+10^5*q+m<10^10 := by rw [e]; norm_num at *; omega
    have fs : ∀ x<10, pad 10 (a+10^5*q) x → x∈D := by rw [e]; exact support
    have endp := h2_from_low_prefix (k := 5) (M := m) (A := fun x => x∈D)
      (by decide) (by norm_num at *; omega) hp fs (d := d) (t := t) (by
        intro x hx hh
        rw [if_neg carry] at hh
        exact hc x (dom d t x hd hx hh))
    simpa only [e] using endp

#print axioms word_mem
#print axioms witnessed
#print axioms alphabet019_h2
end OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.GenericPilot
