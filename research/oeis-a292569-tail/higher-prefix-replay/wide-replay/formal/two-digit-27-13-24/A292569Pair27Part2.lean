import A292569Pair27Pool
namespace A292569TwoDigits
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem blocks27_2 (q : ℕ) (hl : 32 ≤ q) (hu : q < 48) :
    checkBlock 2 7 pool27 q = true := by
  interval_cases q <;> decide

end A292569TwoDigits

