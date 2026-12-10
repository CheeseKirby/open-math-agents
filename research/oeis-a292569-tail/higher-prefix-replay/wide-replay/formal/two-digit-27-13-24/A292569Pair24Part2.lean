import A292569Pair24Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks24_2 (q : ℕ) (hl : 32 ≤ q) (hu : q < 48) :
    checkBlock 2 4 pool24 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

