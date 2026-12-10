import A292569Pair08Part0
import A292569Pair08Part1
import A292569Pair08Part2
import A292569Pair08Part3
namespace A292569TwoDigits
theorem blocks08 (q : ℕ) (hq : q < 64) : checkBlock 0 8 pool08 q = true := by
  by_cases h1 : q < 16
  · exact blocks08_0 q (by omega) h1
  by_cases h2 : q < 32
  · exact blocks08_1 q (by omega) h2
  by_cases h3 : q < 48
  · exact blocks08_2 q (by omega) h3
  · exact blocks08_3 q (by omega) hq

theorem zeroEight_H2 (r : ℕ) (hr : r < B) (hz : twoDigits 0 8 10 r)
    (h0 : seen 10 r 0) (h1 : seen 10 r 8)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M :=
  twoDigits_H2 0 8 pool08 pool08_legal blocks08 r hr hz h0 h1 d hd tail ht

#print axioms zeroEight_H2
end A292569TwoDigits

