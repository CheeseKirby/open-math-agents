import A292569Pair06Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks06_0 (q : ℕ) (hl : 0 ≤ q) (hu : q < 16) :
    checkBlock 0 6 pool06 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

