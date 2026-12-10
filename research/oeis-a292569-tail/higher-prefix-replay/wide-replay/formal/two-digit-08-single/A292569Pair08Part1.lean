import A292569Pair08Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks08_1 (q : ℕ) (hl : 16 ≤ q) (hu : q < 32) :
    checkBlock 0 8 pool08 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

