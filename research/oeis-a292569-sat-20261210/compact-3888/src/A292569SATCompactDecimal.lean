import A292569SATCompactLogic
import OMAReductions.R_oeis_a292569_R1_H2_R1
import A292569NFAWords
set_option maxRecDepth 8192
namespace A292569SATCompactDecimal
open A292569SATCompactLogic (letters panel low mDigit warmAt no_failures)
open A292569NFAWords A292569AvoidDP A292569TwoDigits
def ds (x : Nat → Nat) : List Nat := [x 0,x 1,x 2,x 3]
def cin (t : Fin 3) (x : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => (warmAt w)[t.val]!.carry.toNat
  | j+1 => (x j+mDigit w j+cin t x w j)/10
def out (t : Fin 3) (x : Nat → Nat) (w i : Nat) : Nat := (x i+mDigit w i+cin t x w i)%10
def lo (t : Fin 3) (w : Nat) : Nat := (low[t.val]!+panel[w]!%1000000)%1000000
def padded (t : Fin 3) (x : Nat → Nat) (w : Nat) : List Nat := decDigits 6 (lo t w) ++ ds (out t x w)
def r (t : Fin 3) (x : Nat → Nat) : Nat := low[t.val]!+1000000*val (ds x)
theorem carry_bound (t : Fin 3) (x : Nat → Nat) (hx : ∀ i < 4, x i <10) (w : Nat) (i : Nat)
    (hi : i ≤ 4) : cin t x w i ≤ 1 := by
  induction i with
  | zero => unfold cin; cases (warmAt w)[t.val]!.carry <;> decide
  | succ i ih =>
    have p := hx i (by omega)
    have q := ih (by omega)
    have hv : mDigit w i < 10 := by unfold mDigit; omega
    rw [cin]
    omega

theorem sum_high (t : Fin 3) (x : Nat → Nat) (w : Nat) :
    val (ds x) + val (ds (mDigit w)) + cin t x w 0 =
      val (ds (out t x w)) + 10000 * cin t x w 4 := by
  have e : replay (ds x) (ds (mDigit w)) (cin t x w 0) =
      (ds (out t x w),cin t x w 4) := by
    simp only [ds,replay,out,cin]
  have hs := replay_sum (ds x) (ds (mDigit w)) (cin t x w 0) rfl
  rw [e,show (ds x).length = 4 by rfl] at hs
  exact hs

theorem val_cat (a b : List Nat) : val (a++b)=val a+10^a.length*val b := by
  induction a with
  | nil => simp [val]
  | cons x xs ih =>
    simp only [List.cons_append,val,List.length_cons,ih,pow_succ]
    ring

theorem legal_out (t : Fin 3) (x : Nat → Nat) (w : Nat) : ∀ d ∈ padded t x w, d < 10 := by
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

theorem pad_len (t : Fin 3) (x : Nat → Nat) (w : Nat) : (padded t x w).length=10 := by
  simp [padded,ds,length_digits]
theorem known_cells : ∀ (t : Fin 3) (w : Fin 6),
    low[t.val]!+panel[w.val]! =
      lo t w.val+1000000*(val (ds (mDigit w.val))+(warmAt w.val)[t.val]!.carry.toNat) := by decide

theorem sum_actual (t : Fin 3) (x : Nat → Nat) (w : Nat) (hw : w < 6) :
    r t x+panel[w]! = val (padded t x w)+B*cin t x w 4 := by
  have hk := known_cells t ⟨w,hw⟩
  change low[t.val]!+panel[w]! = lo t w+1000000*(val (ds (mDigit w))+(warmAt w)[t.val]!.carry.toNat) at hk
  have hh := sum_high t x w
  change val (ds x)+val (ds (mDigit w))+(warmAt w)[t.val]!.carry.toNat =
     val (ds (out t x w))+10000*cin t x w 4 at hh
  have hlow : lo t w < 10^6 := by unfold lo; omega
  unfold r padded
  rw [val_cat,length_digits,val_digits 6 _ hlow]
  change low[t.val]!+1000000*val (ds x)+panel[w]! =
    lo t w+1000000*val (ds (out t x w))+10000000000*cin t x w 4
  omega

abbrev R0 := letters
abbrev R1 := A292569SATCompactLogic.rOne
theorem fixed_masks : ∀ (t : Fin 3) (w : Fin 6) (d : Fin 10),
    ((d.val ∈ (warmAt w.val)[t.val]!.r0) ↔ d.val ∈ R0 ∧ d.val ∉ decDigits 6 (lo t w.val)) ∧
    ((d.val ∈ (warmAt w.val)[t.val]!.r1) ↔ d.val ∈ R1 ∧ d.val ∉ decDigits 6 (lo t w.val)) := by decide

theorem low_digits : ∀ (t : Fin 3) (d : Fin 10), d.val ∈ decDigits 6 low[t.val]! ↔ d.val ∈ letters := by decide
theorem low_bound : ∀ t : Fin 3, low[t.val]! < 10^6 := by decide
theorem digits_legal (k p : Nat) : ∀ d ∈ decDigits k p, d < 10 := by
  induction k generalizing p with
  | zero => simp [decDigits]
  | succ k ih =>
    intro d h
    simp only [decDigits,List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · exact ih _ _ h

theorem fixed_input (t : Fin 3) (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) (d : Nat) (hd : d < 10) :
    seen 10 (r t x) d ↔ d ∈ R0 := by
  let word := decDigits 6 low[t.val]! ++ ds x
  have hI (i : Nat) (hi : i<4) : x i < 10 := by
    have h := hx i hi; simp [letters] at h; omega
  have hW : ∀ a ∈ word, a < 10 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact digits_legal _ _ _ h
    · simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact hI _ (by decide)
  have hE : val word = r t x := by
    rw [show word=decDigits 6 low[t.val]! ++ ds x from rfl,val_cat,length_digits,val_digits _ _ (low_bound t)]
    rfl
  have hlen : word.length = 10 := by simp [word,length_digits,ds]
  rw [← hlen,← hE,seen_val word hW]
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (low_digits t ⟨d,hd⟩).1 h
    · simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact hx _ (by decide)
  · intro h
    exact List.mem_append_left _ ((low_digits t ⟨d,hd⟩).2 h)

theorem failure (t : Fin 3) (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) (w : Nat) (hw : w < 6)
    (h : ¬ sufficient (r t x) 8 false panel[w]!) :
    ∃ d ∈ (if cin t x w 4=0 then (warmAt w)[t.val]!.r0 else (warmAt w)[t.val]!.r1),
      ∀ i < 4, out t x w i ≠ d := by
  have hI (i : Nat) (hi : i<4) : x i < 10 := by
    have t := hx i hi; simp [letters] at t; omega
  have hb := carry_bound t x hI w 4 (by decide)
  have hv := val_lt (padded t x w) (legal_out t x w)
  rw [pad_len] at hv
  have hs := sum_actual t x w hw
  have hg (d : Nat) : seen 10 (val (padded t x w)) d ↔ d ∈ padded t x w := by
    have h' := seen_val (padded t x w) (legal_out t x w) d
    rwa [pad_len] at h'
  classical
  by_contra hno
  apply h
  intro d hd
  have noMissing (hn : d ∈ (if cin t x w 4=0 then (warmAt w)[t.val]!.r0 else (warmAt w)[t.val]!.r1)) :
      d ∈ ds (out t x w) := by
    by_contra hh
    apply hno
    refine ⟨d,hn,fun i hi => ?_⟩
    interval_cases i <;> (intro he; apply hh; simp [ds,he])
  by_cases hz : cin t x w 4=0
  · have he : r t x+panel[w]! = val (padded t x w) := by rw [hs,hz]; simp
    rw [if_pos (show r t x+panel[w]!<B by rw [he]; exact hv),he]
    intro hseen _
    apply (hg d).2
    have hm0 := (fixed_masks t ⟨w,hw⟩ ⟨d,hd⟩).1
    have hR := (fixed_input t x hx d hd).1 hseen
    by_cases hp : d ∈ decDigits 6 (lo t w)
    · exact List.mem_append_left _ hp
    · apply List.mem_append_right _
      exact noMissing (by rw [if_pos hz]; exact hm0.2 ⟨hR,hp⟩)
  · have h1 : cin t x w 4=1 := by omega
    have hs' : r t x+panel[w]! = val (padded t x w)+B := by simpa [h1] using hs
    rw [if_neg (show ¬ r t x+panel[w]!<B by omega),show r t x+panel[w]!-B=val (padded t x w) by omega]
    intro hseen hneq _
    have hR : d ∈ R1 := by
      simp only [Bool.false_eq_true,false_and,or_false] at hseen
      rw [fixed_input t x hx d hd] at hseen
      simp [R0,R1,letters,A292569SATCompactLogic.rOne] at hseen ⊢
      omega
    apply (hg d).2
    have hm1 := (fixed_masks t ⟨w,hw⟩ ⟨d,hd⟩).2
    by_cases hp : d ∈ decDigits 6 (lo t w)
    · exact List.mem_append_left _ hp
    · apply List.mem_append_right _
      exact noMissing (by rw [if_neg hz]; exact hm1.2 ⟨hR,hp⟩)

theorem legal_witness : ∀ w : Fin 6,
    1000000000 ≤ panel[w.val]! ∧ panel[w.val]! < B ∧
      ∀ d : Fin 10, d.val ∈ Nat.digits 10 panel[w.val]! := by decide

theorem r_lt (t : Fin 3) (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) : r t x < B := by
  have hI (i : Nat) (hi : i<4) : x i < 10 := by
    have t := hx i hi; simp [letters] at t; omega
  have hV := val_lt (ds x) (by
    intro a h
    simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact hI _ (by decide))
  have hB := low_bound t
  rw [show (ds x).length=4 from rfl] at hV
  unfold r B
  omega

theorem sat_h2 (t : Fin 3) (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) :
    ∃ M < B, Pandigital M ∧ sufficient (r t x) 8 false M := by
  by_contra h
  have hI (i : Nat) (hi : i<4) : x i < 10 := by
    have tt := hx i hi; simp [letters] at tt; omega
  apply no_failures t.val x (out t x) (cin t x) t.isLt hx
    (fun w hw i hi => carry_bound t x hI w i hi)
    (fun w hw i hi => rfl) (fun w hw i hi => rfl) (fun w hw => rfl)
  intro w hw
  apply failure t x hx w hw
  intro hwin
  have hl := legal_witness ⟨w,hw⟩
  exact h ⟨panel[w]!,hl.2.1,fun d hd => hl.2.2 ⟨d,hd⟩,hwin⟩

def Query (R d : Nat) (tail : Bool) : Prop :=
  let s : Nat → Nat → Nat → Prop := fun k => Nat.rec (motive := fun _ => Nat → Nat → Prop)
      (fun _ _ => False) (fun _ ih r x => x = r % 10 ∨ ih (r / 10) x) k
  ∃ M < 10^10, OMA.S_oeis_a292569.Pandigital M ∧
    ∀ x < 10, if R+M < 10^10 then
      s 10 R x → (s 10 R 9 ∨ x ≠ (if tail then 9 else d)) → s 10 (R+M) x
    else
      (s 10 R x ∨ x=d ∨ (tail=true ∧ x=9)) → x ≠ d+1 →
        (tail=true → x ≠ 0) → s 10 (R+M-10^10) x

theorem official_type : OMA.R_oeis_a292569_R1_H2_R1.H2 =
    (∀ R < 10^10, ∀ d < 9, ∀ tail : Bool,
      (tail=false ∨ ¬ A292569TwoDigits.seen 10 R 9) → Query R d tail) := rfl

theorem official_pilot (t : Fin 3) (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) :
    Query (r t x) 8 false := sat_h2 t x hx

#print axioms failure
#print axioms official_pilot
end A292569SATCompactDecimal

