import A292569AvoidDP
import A292569MaskPairs
import A292569NFA
namespace A292569NFAWords
open A292569AvoidDP
open A292569TwoDigits
open A292569NFA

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

def feed : List ℕ → List ℕ → St → St
  | a::as,b::bs,s => feed as bs (step a b s)
  | _, _,s => s

def Valid : List ℕ → List ℕ → St → Prop
  | [], [], _ => True
  | a::as,b::bs,s => legal as.isEmpty s b ∧ Valid as bs (step a b s)
  | _, _, _ => False

theorem raw_exact (inp : List ℕ) (xs : List St) (s : St) :
    s ∈ run false inp xs ↔
      ∃ start ∈ xs, ∃ ms : List ℕ, Valid inp ms start ∧ feed inp ms start = s := by
  induction inp generalizing xs s with
  | nil =>
    constructor
    · intro h
      exact ⟨s,h,[],trivial,rfl⟩
    · rintro ⟨p,hp,ms,hm,he⟩
      cases ms with
      | nil => simpa [run,feed] using (he ▸ hp)
      | cons b bs => simp [Valid] at hm
  | cons a inp ih =>
    simp only [run]
    rw [ih]
    constructor
    · rintro ⟨p,hp,ms,hv,hEq⟩
      obtain ⟨st,hst,hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hp
      exact ⟨st,hst,b::ms,⟨(mem_allowed _ _ _).1 hb,hv⟩,hEq⟩
    · rintro ⟨st,hst,ms,hv,hEq⟩
      cases ms with
      | nil => simp [Valid] at hv
      | cons b bs =>
        obtain ⟨hb,hrest⟩ := hv
        exact ⟨step a b st,List.mem_flatMap.2
          ⟨st,hst,List.mem_map.2 ⟨b,(mem_allowed _ _ _).2 hb,rfl⟩⟩,bs,hrest,hEq⟩

theorem valid_length (inp m : List ℕ) (s : St) (h : Valid inp m s) :
    inp.length=m.length := by
  induction inp generalizing m s with
  | nil => cases m <;> simp_all [Valid]
  | cons a inp ih =>
    cases m with
    | nil => simp [Valid] at h
    | cons b ms => simpa using ih ms _ h.2

theorem valid_legal (inp m : List ℕ) (s : St) (h : Valid inp m s) :
    ∀ b ∈ m, b < 10 := by
  induction inp generalizing m s with
  | nil => cases m <;> simp_all [Valid]
  | cons a inp ih =>
    cases m with
    | nil => simp [Valid] at h
    | cons b m =>
      intro d hd
      have h0 : legal inp.isEmpty s b := h.1
      rcases List.mem_cons.1 hd with rfl | hmem
      · exact h0.1
      · exact ih m _ h.2 d hmem

def TopNonzero : List ℕ → Prop
  | [] => True
  | [a] => a ≠ 0
  | _::b::bs => TopNonzero (b::bs)

theorem valid_top (inp m : List ℕ) (s : St) (hv : Valid inp m s) :
    TopNonzero m := by
  induction inp generalizing m s with
  | nil =>
    cases m with
    | nil => trivial
    | cons _ _ => simp [Valid] at hv
  | cons a inp ih =>
    cases m with
    | nil => simp [Valid] at hv
    | cons b bs =>
      cases bs with
      | nil =>
        cases inp with
        | nil => exact hv.1.2.2 rfl
        | cons x xs => simp [Valid] at hv
      | cons x xs => exact ih (x::xs) _ hv.2

/-- Word model invariants: no information outside used digits, carry and
missing required output digits survives, and leading zero columns are retained. -/
theorem feed_invariants (inp m : List ℕ) (s : St) (hl : inp.length=m.length) :
    (feed inp m s).used = s.used ∪ m.toFinset ∧
    (feed inp m s).carry = (replay inp m s.carry).2 ∧
    (feed inp m s).missing = s.missing \ (replay inp m s.carry).1.toFinset := by
  induction inp generalizing m s with
  | nil =>
    cases m with
    | nil => simp [feed,replay]
    | cons a m => simp at hl
  | cons a inp ih =>
    cases m with
    | nil => simp at hl
    | cons b m =>
      obtain ⟨hu,hc,hm⟩ := ih m (step a b s) (by simpa using hl)
      refine ⟨?_,?_,?_⟩
      · simp only [feed,hu]
        ext x
        simp only [step,Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
        tauto
      · simpa only [feed,replay,step] using hc
      · simp only [feed,hm,replay]
        ext x
        simp only [step,Finset.mem_sdiff,Finset.mem_erase,List.toFinset_cons,Finset.mem_insert]
        tauto

theorem val_pos_of_top (m : List ℕ) (h : TopNonzero m) (hne : m ≠ []) : 0 < val m := by
  induction m with
  | nil => contradiction
  | cons a m ih =>
    cases m with
    | nil =>
      change a ≠ 0 at h
      simp [val]
      omega
    | cons b bs =>
      have hm : TopNonzero (b::bs) := h
      have htail := ih hm (by simp)
      change 0 < a+10*val (b::bs)
      omega

theorem digits_val (m : List ℕ) (h : TopNonzero m) (hl : ∀ b ∈ m, b < 10) :
    Nat.digits 10 (val m) = m := by
  induction m with
  | nil => simp [val]
  | cons a m ih =>
    have ha := hl a (by simp)
    have hTail (x : ℕ) (hx : x ∈ m) : x < 10 := hl x (List.mem_cons_of_mem _ hx)
    cases m with
    | nil =>
      change a ≠ 0 at h
      change Nat.digits 10 (a+10*val []) = [a]
      rw [Nat.digits_add 10 (by decide) a (val []) ha (Or.inl h)]
      simp [val]
    | cons b bs =>
      change TopNonzero (b::bs) at h
      have hv := val_pos_of_top (b::bs) h (by simp)
      rw [val,Nat.digits_add 10 (by decide) a (val (b::bs)) ha (Or.inr (by omega)),ih h hTail]

def Mid : List ℕ → List ℕ → St → Prop
  | [], [], _ => True
  | a::as,b::bs,s => legal false s b ∧ Mid as bs (step a b s)
  | _, _, _ => False

theorem mid_then_valid (p pm q qm : List ℕ) (s : St)
    (hm : Mid p pm s) (hq : q ≠ []) (hv : Valid q qm (feed p pm s)) :
    Valid (p++q) (pm++qm) s := by
  induction p generalizing pm s with
  | nil =>
    cases pm with
    | nil => exact hv
    | cons b bs => simp [Mid] at hm
  | cons a p ih =>
    cases pm with
    | nil => simp [Mid] at hm
    | cons b pm =>
      obtain ⟨hleg,hrest⟩ := hm
      have hempty : (p++q).isEmpty = false := by
        cases q with
        | nil => contradiction
        | cons x xs => simp
      change legal (p++q).isEmpty s b ∧ Valid (p++q) (pm++qm) (step a b s)
      rw [hempty]
      exact ⟨hleg,ih pm _ hrest hv⟩

theorem mid_length (p pm : List ℕ) (s : St) (hm : Mid p pm s) : p.length=pm.length := by
  induction p generalizing pm s with
  | nil => cases pm <;> simp_all [Mid]
  | cons a p ih =>
    cases pm with
    | nil => simp [Mid] at hm
    | cons b pm => simpa using ih pm _ hm.2

theorem feed_append (p pm q qm : List ℕ) (s : St) (hl : p.length=pm.length) :
    feed (p++q) (pm++qm) s = feed q qm (feed p pm s) := by
  induction p generalizing pm s with
  | nil =>
    cases pm with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a p ih =>
    cases pm with
    | nil => simp at hl
    | cons b pm => exact ih pm _ (by simpa using hl)

#print axioms raw_exact
#print axioms feed_invariants
#print axioms digits_val
end A292569NFAWords

