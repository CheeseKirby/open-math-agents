import A292569Pair05Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks05_1 (q : ℕ) (hl : 16 ≤ q) (hu : q < 32) :
    checkBlock 0 5 pool05 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

