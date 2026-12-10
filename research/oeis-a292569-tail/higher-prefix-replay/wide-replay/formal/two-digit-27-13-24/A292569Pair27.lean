import A292569Pair27Part0
import A292569Pair27Part1
import A292569Pair27Part2
import A292569Pair27Part3
namespace A292569TwoDigits
theorem blocks27 (q : ℕ) (hq : q < 64) : checkBlock 2 7 pool27 q = true := by
  by_cases h1 : q < 16
  · exact blocks27_0 q (by omega) h1
  by_cases h2 : q < 32
  · exact blocks27_1 q (by omega) h2
  by_cases h3 : q < 48
  · exact blocks27_2 q (by omega) h3
  · exact blocks27_3 q (by omega) hq

theorem pair27_H2 (r : ℕ) (hr : r < B) (hz : twoDigits 2 7 10 r)
    (h0 : seen 10 r 2) (h1 : seen 10 r 7)
    (d : ℕ) (hd : d < 9) (tail : Bool) (ht : tail = false ∨ ¬ seen 10 r 9) :
    ∃ M < B, Pandigital M ∧ sufficient r d tail M :=
  twoDigits_H2 2 7 pool27 pool27_legal blocks27 r hr hz h0 h1 d hd tail ht

#print axioms pair27_H2
end A292569TwoDigits

