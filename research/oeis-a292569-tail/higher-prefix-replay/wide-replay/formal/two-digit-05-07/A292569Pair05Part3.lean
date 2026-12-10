import A292569Pair05Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks05_3 (q : ℕ) (hl : 48 ≤ q) (hu : q < 64) :
    checkBlock 0 5 pool05 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

