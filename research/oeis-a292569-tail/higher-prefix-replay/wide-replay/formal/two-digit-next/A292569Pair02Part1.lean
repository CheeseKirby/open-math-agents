import A292569Pair02Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks02_1 (q : ℕ) (hl : 16 ≤ q) (hu : q < 32) :
    checkBlock 0 2 pool02 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

