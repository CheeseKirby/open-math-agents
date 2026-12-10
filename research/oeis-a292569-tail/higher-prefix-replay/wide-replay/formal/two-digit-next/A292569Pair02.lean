import A292569Pair02Part0
import A292569Pair02Part1
import A292569Pair02Part2
import A292569Pair02Part3
namespace A292569TwoDigits
theorem blocks02 (q : ℕ) (hq : q < 64) : checkBlock 0 2 pool02 q = true := by
  by_cases h1 : q < 16
  · exact blocks02_0 q (by omega) h1
  by_cases h2 : q < 32
  · exact blocks02_1 q (by omega) h2
  by_cases h3 : q < 48
  · exact blocks02_2 q (by omega) h3
  · exact blocks02_3 q (by omega) hq

theorem zeroTwo_H2 (r : ℕ) (hr : r < B) (hz : twoDigits 0 2 10 r)
    (h0 : seen 10 r 0) (h1 : seen 10 r 2)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M :=
  twoDigits_H2 0 2 pool02 pool02_legal blocks02 r hr hz h0 h1 d hd tail ht

#print axioms zeroTwo_H2
end A292569TwoDigits

