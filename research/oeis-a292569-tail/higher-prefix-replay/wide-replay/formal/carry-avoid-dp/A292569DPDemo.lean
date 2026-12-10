import A292569AvoidDP
import A292569TwoDigitsGeneric
namespace A292569DPDemo
open A292569AvoidDP
open A292569TwoDigits

def val : List ℕ → ℕ
  | [] => 0
  | a::as => a + 10*val as

def decDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,n => n%10 :: decDigits k (n/10)

theorem length_digits (k n : ℕ) : (decDigits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [decDigits,ih]

theorem val_digits (k n : ℕ) (h : n < 10^k) : val (decDigits k n) = n := by
  induction k generalizing n with
  | zero => simp [decDigits,val]; simp at h; omega
  | succ k ih =>
    simp only [decDigits,val]
    rw [ih _ (by rw [pow_succ] at h; omega)]
    omega

theorem val_lt (inp : List ℕ) (legal : ∀ a ∈ inp, a < 10) :
    val inp < 10^inp.length := by
  induction inp with
  | nil => simp [val]
  | cons a inp ih =>
    have ha := legal a (by simp)
    have hi := ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,pow_succ,val]
    omega

theorem seen_val (inp : List ℕ) (legal : ∀ a ∈ inp, a < 10) (x : ℕ) :
    seen inp.length (val inp) x ↔ x ∈ inp := by
  induction inp with
  | nil => simp [seen,val]
  | cons a inp ih =>
    have ha := legal a (by simp)
    have hi := ih (fun y hy => legal y (List.mem_cons_of_mem _ hy))
    have hmod : (a+10*val inp)%10=a := by omega
    have hdiv : (a+10*val inp)/10=val inp := by omega
    rw [List.length_cons,seen,val,hmod,hdiv,hi,List.mem_cons]

theorem replay_len (inp ms : List ℕ) (cin : ℕ) (hl : inp.length = ms.length) :
    (replay inp ms cin).1.length = inp.length := by
  induction inp generalizing ms cin with
  | nil => simp [replay]
  | cons a inp ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [replay,List.length_cons]
      rw [ih ms _ (by simpa using hl)]

theorem replay_digit (inp ms : List ℕ) (cin : ℕ) :
    ∀ x ∈ (replay inp ms cin).1, x < 10 := by
  induction inp generalizing ms cin with
  | nil => simp [replay]
  | cons a inp ih =>
    cases ms with
    | nil => simp [replay]
    | cons m ms =>
      intro x hx
      change x ∈ (a+m+cin)%10 :: (replay inp ms ((a+m+cin)/10)).1 at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact ih ms _ x hx

theorem replay_carry (inp ms : List ℕ) (cin : ℕ) (hc : cin ≤ 1)
    (hi : ∀ x ∈ inp, x < 10) (hm : ∀ x ∈ ms, x < 10) :
    (replay inp ms cin).2 ≤ 1 := by
  induction inp generalizing ms cin with
  | nil => exact hc
  | cons a inp ih =>
    cases ms with
    | nil => exact hc
    | cons m ms =>
      have ha := hi a (by simp)
      have hh := hm m (by simp)
      exact ih ms _ (by omega) (fun x hx => hi x (List.mem_cons_of_mem _ hx))
        (fun x hx => hm x (List.mem_cons_of_mem _ hx))

theorem replay_sum (inp ms : List ℕ) (cin : ℕ) (hl : inp.length = ms.length) :
    val inp + val ms + cin =
      val (replay inp ms cin).1 + 10^inp.length * (replay inp ms cin).2 := by
  induction inp generalizing ms cin with
  | nil =>
    have : ms = [] := List.length_eq_zero_iff.1 hl.symm
    subst ms
    simp [replay,val]
  | cons a inp ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      have h0 := ih ms ((a+m+cin)/10) (by simpa using hl)
      have h1 : a+m+cin = (a+m+cin)%10+10*((a+m+cin)/10) := by omega
      simp only [replay,val,List.length_cons,pow_succ]
      linear_combination 10*h0+h1

theorem replay_append (inp ms tail tm : List ℕ) (cin : ℕ) (hl : inp.length = ms.length) :
    replay (inp++tail) (ms++tm) cin =
      let p := replay inp ms cin
      let q := replay tail tm p.2
      (p.1++q.1,q.2) := by
  induction inp generalizing ms cin with
  | nil =>
    have : ms = [] := List.length_eq_zero_iff.1 hl.symm
    subst ms
    simp [replay]
  | cons a inp ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.cons_append,replay]
      rw [ih ms _ (by simpa using hl)]

def low : List ℕ := [7,7,7,9,8]
def alphabet : List ℕ := [7,8,9]
def A : Finset ℕ := {7,8,9}

def needed (d c : ℕ) : Finset ℕ :=
  if c = 0 then A else (insert d A).erase (d+1)

def witness (d : Fin 9) : ℕ :=
  ([1695748320,6743891502,6743891502,1695748320,8239507641,7934186052,
    8436579120,1695748320,1695748320] : List ℕ)[d.val]' d.isLt

def lowM (d : Fin 9) : List ℕ := (decDigits 10 (witness d)).take 5
def highM (d : Fin 9) : List ℕ := (decDigits 10 (witness d)).drop 5
def start (d : Fin 9) : List ℕ × ℕ := replay low (lowM d) 0

theorem witness_bounds : ∀ d : Fin 9, witness d < B ∧ ∀ x : Fin 10, (x:ℕ) ∈ Nat.digits 10 (witness d) := by decide

theorem carry_checked : ∀ d : Fin 9, ∀ c : Fin 2, ∀ x : Fin 10,
    (x : ℕ) ∈ needed d c →
    (x : ℕ) ∈ (start d).1 ∨
      accepts alphabet (some (x : ℕ)) c (highM d) ∅ (start d).2 = false := by decide

theorem all_digit_checked : ∀ d : Fin 9, ∀ x : Fin 10,
    (x : ℕ) ∈ needed d 0 ∨ (x : ℕ) ∉ needed d 0 := by decide

/-- Exact low-mask condition for the 243 words whose five least significant
digits are 89777 and whose five remaining digits come from {7,8,9}. -/
theorem demo_H2 (tailIn : List ℕ) (hlen : tailIn.length = 5)
    (ha : ∀ a ∈ tailIn, a ∈ alphabet) (d : Fin 9) :
    ∃ M < B, Pandigital M ∧ sufficient (val (low++tailIn)) d false M := by
  let I := low++tailIn
  let MD := decDigits 10 (witness d)
  let S := (replay I MD 0).1
  let Cout := (replay I MD 0).2
  have hw := witness_bounds d
  have iLen : I.length = 10 := by simp [I,low,hlen]
  have mLen : MD.length = 10 := length_digits _ _
  have sLen : S.length = 10 := (replay_len I MD 0 (by omega)).trans iLen
  have sLegal : ∀ x ∈ S, x < 10 := replay_digit I MD 0
  have iOnly : ∀ x ∈ I, x ∈ A := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · simp [low,A] at hx ⊢
      tauto
    · simpa [A,alphabet] using ha x hx
  have iLegal : ∀ x ∈ I, x < 10 := by
    intro x hx
    have h := iOnly x hx
    simp [A] at h
    omega
  have mLegal (k r : ℕ) : ∀ x ∈ decDigits k r, x < 10 := by
    induction k generalizing r with
    | zero => simp [decDigits]
    | succ k ih =>
      intro x hx
      rw [decDigits,List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact ih _ x hx
  have cBound : Cout ≤ 1 := replay_carry I MD 0 (by decide) iLegal (mLegal _ _)
  have sum : val I + witness d = val S + B*Cout := by
    have hs := replay_sum I MD 0 (by omega)
    simpa only [MD, val_digits 10 _ hw.1,Nat.add_zero,iLen] using hs
  have sBound : val S < B := by simpa only [sLen] using val_lt S sLegal
  have sSeen (x : ℕ) : seen 10 (val S) x ↔ x ∈ S := by
    rw [← sLen]; exact seen_val S sLegal x
  have iSeen (x : ℕ) : seen 10 (val I) x ↔ x ∈ I := by
    rw [← iLen]; exact seen_val I iLegal x
  have sp : replay I MD 0 =
      ((start d).1 ++ (replay tailIn (highM d) (start d).2).1,
       (replay tailIn (highM d) (start d).2).2) := by
    have splitM : lowM d ++ highM d = MD := List.take_append_drop _ _
    have lp : low.length = (lowM d).length := by
      simp [low,lowM,length_digits]
    dsimp only [I]
    rw [← splitM,replay_append low (lowM d) tailIn (highM d) 0 lp]
    rfl
  have tailLen : tailIn.length = (highM d).length := by simp [highM,length_digits,hlen]
  have outputMask (x : ℕ) (hx : x < 10) (hn : x ∈ needed d Cout) : x ∈ S := by
    have hh := carry_checked d ⟨Cout,by omega⟩ ⟨x,hx⟩ hn
    change x ∈ (start d).1 ∨
      accepts alphabet (some x) Cout (highM d) ∅ (start d).2 = false at hh
    change x ∈ (replay I MD 0).1
    rw [sp,List.mem_append]
    rcases hh with h | h
    · exact Or.inl h
    · have ce : (replay tailIn (highM d) (start d).2).2 = Cout := by
        change (replay tailIn (highM d) (start d).2).2 = (replay I MD 0).2
        rw [sp]
      exact Or.inr (noAvoid_forces alphabet ∅ (highM d) tailIn (start d).2 Cout x
        tailLen ha (by simp) ce h)
  refine ⟨witness d,hw.1,fun x hx => hw.2 ⟨x,hx⟩,?_⟩
  intro x hx
  change (if val I+witness d < B then _ else _)
  by_cases hc : Cout = 0
  · have he : val I + witness d = val S := by simpa only [hc,Nat.mul_zero,Nat.add_zero] using sum
    rw [if_pos (by rwa [he]),he,sSeen]
    intro hxIn _
    exact outputMask x hx (by
      rw [hc,needed,if_pos rfl]
      exact iOnly x ((iSeen x).1 hxIn))
  · have hc1 : Cout = 1 := by omega
    have he : val I+witness d = val S+B := by simpa only [hc1,Nat.mul_one] using sum
    rw [if_neg (by rw [he]; omega),show val I+witness d-B = val S by omega,sSeen]
    intro need hxNext _
    apply outputMask x hx
    simp only [needed,if_neg hc,Finset.mem_erase,Finset.mem_insert]
    refine ⟨hxNext,?_⟩
    rcases need with h | h | h
    · exact Or.inr (iOnly x ((iSeen x).1 h))
    · exact Or.inl h
    · simp at h

#print axioms demo_H2
end A292569DPDemo

