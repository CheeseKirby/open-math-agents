import A292569Pair13Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks13_3 (q : ℕ) (hl : 48 ≤ q) (hu : q < 64) :
    checkBlock 1 3 pool13 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

