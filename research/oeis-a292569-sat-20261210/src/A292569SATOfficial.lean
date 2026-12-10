import A292569SATLink
import OMAReductions.R_oeis_a292569_R1_H2_R1

namespace A292569SATOfficial
open A292569SATLink A292569SATStructure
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

theorem pilot (x : Nat → Nat) (hx : ∀ i < 4, x i ∈ letters) : Query (r x) 8 false :=
  sat_h2 x hx
#print axioms official_type
#print axioms pilot
end A292569SATOfficial
