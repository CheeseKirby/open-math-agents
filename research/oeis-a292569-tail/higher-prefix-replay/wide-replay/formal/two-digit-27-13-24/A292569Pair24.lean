import A292569Pair24Part0
import A292569Pair24Part1
import A292569Pair24Part2
import A292569Pair24Part3
namespace A292569TwoDigits
theorem blocks24 (q : ℕ) (hq : q < 64) : checkBlock 2 4 pool24 q = true := by
  by_cases h1 : q < 16
  · exact blocks24_0 q (by omega) h1
  by_cases h2 : q < 32
  · exact blocks24_1 q (by omega) h2
  by_cases h3 : q < 48
  · exact blocks24_2 q (by omega) h3
  · exact blocks24_3 q (by omega) hq

theorem pair24_H2 (r : ℕ) (hr : r < B) (hz : twoDigits 2 4 10 r)
    (h0 : seen 10 r 2) (h1 : seen 10 r 4)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M :=
  twoDigits_H2 2 4 pool24 pool24_legal blocks24 r hr hz h0 h1 d hd tail ht

#print axioms pair24_H2
end A292569TwoDigits

