import A292569LocalColumns
namespace OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
open OMA.S_oeis_a292569

def A248 (x : Nat) : Prop := x=2 ∨ x=4 ∨ x=8

private theorem pad3 (n x : Nat) :
    pad 3 n x ↔ x = n%10 ∨ x = (n/10)%10 ∨ x = (n/10/10)%10 ∨ False := Iff.rfl
private def SuffixCert (a : Nat) : Prop :=
  ∃ m < 2000000000, Pandigital m ∧ ∀ x, A248 x → pad 3 (a+m) x

private theorem suffix222 : SuffixCert 222 := by
  refine ⟨1345789026, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix224 : SuffixCert 224 := by
  refine ⟨1356789024, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix228 : SuffixCert 228 := by
  refine ⟨1234789056, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix242 : SuffixCert 242 := by
  refine ⟨1356789042, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix244 : SuffixCert 244 := by
  refine ⟨1045679238, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix248 : SuffixCert 248 := by
  refine ⟨1245789036, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix282 : SuffixCert 282 := by
  refine ⟨1036789542, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix284 : SuffixCert 284 := by
  refine ⟨1023578964, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix288 : SuffixCert 288 := by
  refine ⟨1234578960, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix422 : SuffixCert 422 := by
  refine ⟨1034579826, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix424 : SuffixCert 424 := by
  refine ⟨1035679824, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix428 : SuffixCert 428 := by
  refine ⟨1345679820, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix442 : SuffixCert 442 := by
  refine ⟨1234579806, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix444 : SuffixCert 444 := by
  refine ⟨1235679804, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix448 : SuffixCert 448 := by
  refine ⟨1024579836, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix482 : SuffixCert 482 := by
  refine ⟨1345679802, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix484 : SuffixCert 484 := by
  refine ⟨1023589764, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix488 : SuffixCert 488 := by
  refine ⟨1234589760, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix822 : SuffixCert 822 := by
  refine ⟨1035789426, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix824 : SuffixCert 824 := by
  refine ⟨1235789460, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix828 : SuffixCert 828 := by
  refine ⟨1356789420, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix842 : SuffixCert 842 := by
  refine ⟨1235789406, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix844 : SuffixCert 844 := by
  refine ⟨1023679584, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix848 : SuffixCert 848 := by
  refine ⟨1025789436, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix882 : SuffixCert 882 := by
  refine ⟨1356789402, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix884 : SuffixCert 884 := by
  refine ⟨1025789364, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem suffix888 : SuffixCert 888 := by
  refine ⟨1245789360, by decide, ?_, ?_⟩
  · intro x hx
    interval_cases x <;> decide
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> (rw [pad3]; decide)

private theorem all_suffixes {x y z : Nat} (hx : A248 x) (hy : A248 y) (hz : A248 z) :
    SuffixCert (100*x+10*y+z) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  all_goals first
      | exact suffix222
      | exact suffix224
      | exact suffix228
      | exact suffix242
      | exact suffix244
      | exact suffix248
      | exact suffix282
      | exact suffix284
      | exact suffix288
      | exact suffix422
      | exact suffix424
      | exact suffix428
      | exact suffix442
      | exact suffix444
      | exact suffix448
      | exact suffix482
      | exact suffix484
      | exact suffix488
      | exact suffix822
      | exact suffix824
      | exact suffix828
      | exact suffix842
      | exact suffix844
      | exact suffix848
      | exact suffix882
      | exact suffix884
      | exact suffix888

/-- For a padded ten-place input whose digits belong to {2,4,8}, a top
seven-place part less than eight million leaves an entire arithmetic family
that is certified solely by its last three places. -/
theorem alphabet248_low_h2 {x y z q : Nat}
    (hx : A248 x) (hy : A248 y) (hz : A248 z) (hq : q < 8000000)
    (support : ∀ w < 10, pad 10 ((100*x+10*y+z)+1000*q) w → A248 w) :
    let r := (100*x+10*y+z)+1000*q
    ∀ d < 9, ∀ t : Bool, (t = false ∨ ¬ pad 10 r 9) →
      ∃ m < 10^10, Pandigital m ∧ ∀ w < 10,
        if r+m < 10^10 then
          pad 10 r w → (pad 10 r 9 ∨ w ≠ (if t then 9 else d)) → pad 10 (r+m) w
        else (pad 10 r w ∨ w = d ∨ (t = true ∧ w = 9)) →
          w ≠ d+1 → (t = true → w ≠ 0) → pad 10 (r+m-10^10) w := by
  intro r d hd t ht
  obtain ⟨m, hm, hp, hc⟩ := all_suffixes hx hy hz
  have small : 100*x+10*y+z < 1000 := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> decide
  have hs : (100*x+10*y+z)+10^3*q+m < 10^10 := by
    norm_num at *
    omega
  apply h2_from_low_prefix (k := 3) (M := m) (A := A248) (by decide) (by omega) hp support
  intro w _
  rw [if_pos hs]
  exact hc w

#print axioms alphabet248_low_h2
end OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
