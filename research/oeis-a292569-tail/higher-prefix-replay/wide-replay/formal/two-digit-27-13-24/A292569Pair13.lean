import A292569Pair13Part0
import A292569Pair13Part1
import A292569Pair13Part2
import A292569Pair13Part3
namespace A292569TwoDigits
theorem blocks13 (q : ℕ) (hq : q < 64) : checkBlock 1 3 pool13 q = true := by
  by_cases h1 : q < 16
  · exact blocks13_0 q (by omega) h1
  by_cases h2 : q < 32
  · exact blocks13_1 q (by omega) h2
  by_cases h3 : q < 48
  · exact blocks13_2 q (by omega) h3
  · exact blocks13_3 q (by omega) hq

theorem pair13_H2 (r : ℕ) (hr : r < B) (hz : twoDigits 1 3 10 r)
    (h0 : seen 10 r 1) (h1 : seen 10 r 3)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M :=
  twoDigits_H2 1 3 pool13 pool13_legal blocks13 r hr hz h0 h1 d hd tail ht

#print axioms pair13_H2
end A292569TwoDigits

