import A292569SATBind
import A292569NFAWords
set_option maxRecDepth 8192
namespace A292569SATLink
open A292569SATSemantic A292569SATStructure
open A292569NFAWords A292569AvoidDP A292569TwoDigits

def eAt (w : Nat) : Entry := panel[w]?.getD ⟨0,false,[],[]⟩
def ds (x : Nat → Nat) : List Nat := [x 0,x 1,x 2,x 3]
def cin (x : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => (eAt w).carry.toNat
  | j+1 => (x j+md (eAt w) j+cin x w j)/10
def out (x : Nat → Nat) (w i : Nat) : Nat := (x i+md (eAt w) i+cin x w i)%10
def lo (w : Nat) : Nat := (962740+(eAt w).M%1000000)%1000000
def padded (x : Nat → Nat) (w : Nat) : List Nat := decDigits 6 (lo w) ++ ds (out x w)
def r (x : Nat → Nat) : Nat := 962740+1000000*val (ds x)

theorem carry_bound (x : Nat → Nat) (hx : ∀ i < 4, x i <10) (w : Nat) (i : Nat)
    (hi : i ≤ 4) : cin x w i ≤ 1 := by
  induction i with
  | zero => unfold cin; cases (eAt w).carry <;> decide
  | succ i ih =>
    have p := hx i (by omega)
    have q := ih (by omega)
    have t : md (eAt w) i < 10 := by unfold md; omega
    rw [cin]
    omega

theorem sum_high (x : Nat → Nat) (w : Nat) :
    val (ds x) + val (ds (md (eAt w))) + cin x w 0 =
      val (ds (out x w)) + 10000 * cin x w 4 := by
  have e : replay (ds x) (ds (md (eAt w))) (cin x w 0) =
      (ds (out x w),cin x w 4) := by
    simp only [ds,replay,out,cin]
  have hs := replay_sum (ds x) (ds (md (eAt w))) (cin x w 0) rfl
  rw [e,show (ds x).length = 4 by rfl] at hs
  exact hs

theorem val_cat (a b : List Nat) : val (a++b)=val a+10^a.length*val b := by
  induction a with
  | nil => simp [val]
  | cons x xs ih =>
    simp only [List.cons_append,val,List.length_cons,ih,pow_succ]
    ring

theorem legal_out (x : Nat → Nat) (w : Nat) : ∀ d ∈ padded x w, d < 10 := by
  have aux (k p : Nat) : ∀ d ∈ decDigits k p, d < 10 := by
    induction k generalizing p with
    | zero => simp [decDigits]
    | succ k ih =>
      intro d h
      simp only [decDigits,List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · exact ih _ _ h
  intro d h
  rcases List.mem_append.mp h with h | h
  · exact aux _ _ _ h
  · simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> unfold out <;> omega

theorem pad_len (x : Nat → Nat) (w : Nat) : (padded x w).length=10 := by
  simp [padded,ds,length_digits]
theorem known_cells : ∀ w : Fin 5,
    962740+(eAt w).M+1000000*(cin (fun _ => 0) w 0) =
      lo w+1000000*val (ds (md (eAt w)))+2000000*(cin (fun _ => 0) w 0) := by decide

theorem sum_actual (x : Nat → Nat) (w : Nat) (hw : w < 5) :
    r x+(eAt w).M = val (padded x w)+B*cin x w 4 := by
  have hk := known_cells ⟨w,hw⟩
  change 962740+(eAt w).M+1000000*(eAt w).carry.toNat =
    lo w+1000000*val (ds (md (eAt w)))+2000000*(eAt w).carry.toNat at hk
  have hh := sum_high x w
  change val (ds x)+val (ds (md (eAt w)))+(eAt w).carry.toNat =
     val (ds (out x w))+10000*cin x w 4 at hh
  have hlow : lo w < 10^6 := by unfold lo; omega
  unfold r padded
  rw [val_cat,length_digits,val_digits 6 _ hlow]
  change 962740+1000000*val (ds x)+(eAt w).M =
    lo w+1000000*val (ds (out x w))+10000000000*cin x w 4
  omega

def R0 : List Nat := [0,2,4,6,7,9]
def R1 : List Nat := [0,2,4,6,7,8]
theorem fixed_masks : ∀ (w : Fin 5) (d : Fin 10),
    ((d.val ∈ (eAt w).r0) ↔ d.val ∈ R0 ∧ d.val ∉ decDigits 6 (lo w)) ∧
    ((d.val ∈ (eAt w).r1) ↔ d.val ∈ R1 ∧ d.val ∉ decDigits 6 (lo w)) := by decide

theorem fixed_input (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) (d : Nat) :
    seen 10 (r x) d ↔ d ∈ R0 := by
  let word := [0,4,7,2,6,9] ++ ds x
  have hI (i : Nat) (hi : i<4) : x i < 10 := by
    have t := hx i hi; simp [letters] at t; omega
  have hW : ∀ a ∈ word, a < 10 := by
    intro a ha
    simp only [word,ds,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
      first | decide | apply hI; decide
  have hE : val word = r x := by rw [show word=[0,4,7,2,6,9]++ds x from rfl,val_cat]; rfl
  rw [show 10=word.length by rfl,← hE,seen_val word hW]
  simp only [word,List.mem_append]
  constructor
  · intro h
    rcases h with h | h
    · simp [R0] at *; omega
    · simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact hx _ (by decide)
  · intro h
    left; simp [R0] at *; omega

theorem failure (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) (w : Nat) (hw : w < 5)
    (h : ¬ sufficient (r x) 8 false (eAt w).M) :
    ∃ d ∈ (if cin x w 4=0 then (eAt w).r0 else (eAt w).r1),
      ∀ i < 4, out x w i ≠ d := by
  have hI (i : Nat) (hi : i<4) : x i < 10 := by
    have t := hx i hi; simp [letters] at t; omega
  have hb := carry_bound x hI w 4 (by decide)
  have hv := val_lt (padded x w) (legal_out x w)
  rw [pad_len] at hv
  have hs := sum_actual x w hw
  have hg (d : Nat) : seen 10 (val (padded x w)) d ↔ d ∈ padded x w := by
    have h' := seen_val (padded x w) (legal_out x w) d
    rwa [pad_len] at h'
  classical
  by_contra hno
  apply h
  intro d hd
  have noMissing (hn : d ∈ (if cin x w 4=0 then (eAt w).r0 else (eAt w).r1)) :
      d ∈ ds (out x w) := by
    by_contra hh
    apply hno
    refine ⟨d,hn,fun i hi => ?_⟩
    interval_cases i <;> (intro he; apply hh; simp [ds,he])
  by_cases hz : cin x w 4=0
  · have he : r x+(eAt w).M = val (padded x w) := by rw [hs,hz]; simp
    rw [if_pos (show r x+(eAt w).M<B by rw [he]; exact hv),he]
    intro hseen _
    apply (hg d).2
    have hm0 := (fixed_masks ⟨w,hw⟩ ⟨d,hd⟩).1
    have hR := (fixed_input x hx d).1 hseen
    by_cases hp : d ∈ decDigits 6 (lo w)
    · exact List.mem_append_left _ hp
    · apply List.mem_append_right _
      exact noMissing (by rw [if_pos hz]; exact hm0.2 ⟨hR,hp⟩)
  · have h1 : cin x w 4=1 := by omega
    have hs' : r x+(eAt w).M = val (padded x w)+B := by simpa [h1] using hs
    rw [if_neg (show ¬ r x+(eAt w).M<B by omega),show r x+(eAt w).M-B=val (padded x w) by omega]
    intro hseen hneq _
    have hR : d ∈ R1 := by
      simp only [Bool.false_eq_true,false_and,or_false] at hseen
      rw [fixed_input x hx] at hseen
      simp [R0,R1] at *
      omega
    apply (hg d).2
    have hm1 := (fixed_masks ⟨w,hw⟩ ⟨d,hd⟩).2
    by_cases hp : d ∈ decDigits 6 (lo w)
    · exact List.mem_append_left _ hp
    · apply List.mem_append_right _
      exact noMissing (by rw [if_neg hz]; exact hm1.2 ⟨hR,hp⟩)

theorem build_countermodel (n : Nat) (hn : n ≤ 5) (x : Nat → Nat)
    (hx : ∀ i < 4, x i ∈ letters)
    (ha : ∀ w < n, ¬ sufficient (r x) 8 false (eAt w).M) :
    Sat (valuation 4 x (out x) (cin x)) (form n) := by
  have hI (i : Nat) (hi : i<4) : x i < 10 := by
    have t := hx i hi; simp [letters] at t; omega
  apply sat_form n x (out x) (cin x) hx
  intro w hw
  exact sat_body x (out x) (cin x) w (eAt w) hI (fun i hi => carry_bound x hI w i hi)
    rfl (fun _ _ => rfl) (fun _ _ => rfl) (failure x hx w (by omega) (ha w hw))

theorem legal_witness : ∀ w : Fin 5,
    1000000000 ≤ (eAt w).M ∧ (eAt w).M < B ∧ ∀ d : Fin 10, d.val ∈ Nat.digits 10 (eAt w).M := by decide

theorem sat_h2 (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) :
    ∃ M < B, Pandigital M ∧ sufficient (r x) 8 false M := by
  by_contra h
  apply A292569SATBind.no_countermodel _ (build_countermodel 5 (by decide) x hx ?_)
  intro w hw hwin
  have hl := legal_witness ⟨w,hw⟩
  exact h ⟨(eAt w).M,hl.2.1,fun d hd => hl.2.2 ⟨d,hd⟩,hwin⟩

#print axioms build_countermodel
#print axioms sat_h2
end A292569SATLink

