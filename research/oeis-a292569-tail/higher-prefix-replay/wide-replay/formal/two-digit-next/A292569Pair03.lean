import A292569Pair03Part0
import A292569Pair03Part1
import A292569Pair03Part2
import A292569Pair03Part3
namespace A292569TwoDigits
theorem blocks03 (q : ℕ) (hq : q < 64) : checkBlock 0 3 pool03 q = true := by
  by_cases h1 : q < 16
  · exact blocks03_0 q (by omega) h1
  by_cases h2 : q < 32
  · exact blocks03_1 q (by omega) h2
  by_cases h3 : q < 48
  · exact blocks03_2 q (by omega) h3
  · exact blocks03_3 q (by omega) hq

theorem zeroThree_H2 (r : ℕ) (hr : r < B) (hz : twoDigits 0 3 10 r)
    (h0 : seen 10 r 0) (h1 : seen 10 r 3)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M :=
  twoDigits_H2 0 3 pool03 pool03_legal blocks03 r hr hz h0 h1 d hd tail ht

#print axioms zeroThree_H2
end A292569TwoDigits

