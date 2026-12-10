import A292569Pair13Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks13_0 (q : ℕ) (hl : 0 ≤ q) (hu : q < 16) :
    checkBlock 1 3 pool13 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

