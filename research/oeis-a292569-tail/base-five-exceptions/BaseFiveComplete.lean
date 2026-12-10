import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases

namespace BaseFive

def Pandigital (n : ℕ) : Prop := ∀ d : Fin 5, d.val ∈ Nat.digits 5 n

instance (n : ℕ) : Decidable (Pandigital n) :=
  inferInstanceAs (Decidable (∀ d : Fin 5, d.val ∈ Nat.digits 5 n))

set_option maxRecDepth 4000 in
private theorem b000 : ∀ k : Fin 125, ¬ (Pandigital (0 + k.val) ∧ Pandigital (1366 + (0 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b001 : ∀ k : Fin 125, ¬ (Pandigital (125 + k.val) ∧ Pandigital (1366 + (125 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b002 : ∀ k : Fin 125, ¬ (Pandigital (250 + k.val) ∧ Pandigital (1366 + (250 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b003 : ∀ k : Fin 125, ¬ (Pandigital (375 + k.val) ∧ Pandigital (1366 + (375 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b004 : ∀ k : Fin 125, ¬ (Pandigital (500 + k.val) ∧ Pandigital (1366 + (500 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b010 : ∀ k : Fin 125, ¬ (Pandigital (625 + k.val) ∧ Pandigital (1366 + (625 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b011 : ∀ k : Fin 125, ¬ (Pandigital (750 + k.val) ∧ Pandigital (1366 + (750 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b012 : ∀ k : Fin 125, ¬ (Pandigital (875 + k.val) ∧ Pandigital (1366 + (875 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b013 : ∀ k : Fin 125, ¬ (Pandigital (1000 + k.val) ∧ Pandigital (1366 + (1000 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b014 : ∀ k : Fin 125, ¬ (Pandigital (1125 + k.val) ∧ Pandigital (1366 + (1125 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b020 : ∀ k : Fin 125, ¬ (Pandigital (1250 + k.val) ∧ Pandigital (1366 + (1250 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b021 : ∀ k : Fin 125, ¬ (Pandigital (1375 + k.val) ∧ Pandigital (1366 + (1375 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b022 : ∀ k : Fin 125, ¬ (Pandigital (1500 + k.val) ∧ Pandigital (1366 + (1500 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b023 : ∀ k : Fin 125, ¬ (Pandigital (1625 + k.val) ∧ Pandigital (1366 + (1625 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b024 : ∀ k : Fin 125, ¬ (Pandigital (1750 + k.val) ∧ Pandigital (1366 + (1750 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b030 : ∀ k : Fin 125, ¬ (Pandigital (1875 + k.val) ∧ Pandigital (1366 + (1875 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b031 : ∀ k : Fin 125, ¬ (Pandigital (2000 + k.val) ∧ Pandigital (1366 + (2000 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b032 : ∀ k : Fin 125, ¬ (Pandigital (2125 + k.val) ∧ Pandigital (1366 + (2125 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b033 : ∀ k : Fin 125, ¬ (Pandigital (2250 + k.val) ∧ Pandigital (1366 + (2250 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b034 : ∀ k : Fin 125, ¬ (Pandigital (2375 + k.val) ∧ Pandigital (1366 + (2375 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b040 : ∀ k : Fin 125, ¬ (Pandigital (2500 + k.val) ∧ Pandigital (1366 + (2500 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b041 : ∀ k : Fin 125, ¬ (Pandigital (2625 + k.val) ∧ Pandigital (1366 + (2625 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b042 : ∀ k : Fin 125, ¬ (Pandigital (2750 + k.val) ∧ Pandigital (1366 + (2750 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b043 : ∀ k : Fin 125, ¬ (Pandigital (2875 + k.val) ∧ Pandigital (1366 + (2875 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b044 : ∀ k : Fin 125, ¬ (Pandigital (3000 + k.val) ∧ Pandigital (1366 + (3000 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b100 : ∀ k : Fin 125, ¬ (Pandigital (0 + k.val) ∧ Pandigital (1398 + (0 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b101 : ∀ k : Fin 125, ¬ (Pandigital (125 + k.val) ∧ Pandigital (1398 + (125 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b102 : ∀ k : Fin 125, ¬ (Pandigital (250 + k.val) ∧ Pandigital (1398 + (250 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b103 : ∀ k : Fin 125, ¬ (Pandigital (375 + k.val) ∧ Pandigital (1398 + (375 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b104 : ∀ k : Fin 125, ¬ (Pandigital (500 + k.val) ∧ Pandigital (1398 + (500 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b110 : ∀ k : Fin 125, ¬ (Pandigital (625 + k.val) ∧ Pandigital (1398 + (625 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b111 : ∀ k : Fin 125, ¬ (Pandigital (750 + k.val) ∧ Pandigital (1398 + (750 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b112 : ∀ k : Fin 125, ¬ (Pandigital (875 + k.val) ∧ Pandigital (1398 + (875 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b113 : ∀ k : Fin 125, ¬ (Pandigital (1000 + k.val) ∧ Pandigital (1398 + (1000 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b114 : ∀ k : Fin 125, ¬ (Pandigital (1125 + k.val) ∧ Pandigital (1398 + (1125 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b120 : ∀ k : Fin 125, ¬ (Pandigital (1250 + k.val) ∧ Pandigital (1398 + (1250 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b121 : ∀ k : Fin 125, ¬ (Pandigital (1375 + k.val) ∧ Pandigital (1398 + (1375 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b122 : ∀ k : Fin 125, ¬ (Pandigital (1500 + k.val) ∧ Pandigital (1398 + (1500 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b123 : ∀ k : Fin 125, ¬ (Pandigital (1625 + k.val) ∧ Pandigital (1398 + (1625 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b124 : ∀ k : Fin 125, ¬ (Pandigital (1750 + k.val) ∧ Pandigital (1398 + (1750 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b130 : ∀ k : Fin 125, ¬ (Pandigital (1875 + k.val) ∧ Pandigital (1398 + (1875 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b131 : ∀ k : Fin 125, ¬ (Pandigital (2000 + k.val) ∧ Pandigital (1398 + (2000 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b132 : ∀ k : Fin 125, ¬ (Pandigital (2125 + k.val) ∧ Pandigital (1398 + (2125 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b133 : ∀ k : Fin 125, ¬ (Pandigital (2250 + k.val) ∧ Pandigital (1398 + (2250 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b134 : ∀ k : Fin 125, ¬ (Pandigital (2375 + k.val) ∧ Pandigital (1398 + (2375 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b140 : ∀ k : Fin 125, ¬ (Pandigital (2500 + k.val) ∧ Pandigital (1398 + (2500 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b141 : ∀ k : Fin 125, ¬ (Pandigital (2625 + k.val) ∧ Pandigital (1398 + (2625 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b142 : ∀ k : Fin 125, ¬ (Pandigital (2750 + k.val) ∧ Pandigital (1398 + (2750 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b143 : ∀ k : Fin 125, ¬ (Pandigital (2875 + k.val) ∧ Pandigital (1398 + (2875 + k.val))) := by decide

set_option maxRecDepth 4000 in
private theorem b144 : ∀ k : Fin 125, ¬ (Pandigital (3000 + k.val) ∧ Pandigital (1398 + (3000 + k.val))) := by decide

private theorem noPairBlocks (n : Fin 2) (i : Fin 5) (j : Fin 5) :
    ∀ k : Fin 125, ¬ (Pandigital (625 * i.val + 125 * j.val + k.val) ∧
      Pandigital ((if n.val = 0 then 1366 else 1398) + (625 * i.val + 125 * j.val + k.val))) := by
  fin_cases n <;> fin_cases i <;> fin_cases j
  · simpa using b000
  · simpa using b001
  · simpa using b002
  · simpa using b003
  · simpa using b004
  · simpa using b010
  · simpa using b011
  · simpa using b012
  · simpa using b013
  · simpa using b014
  · simpa using b020
  · simpa using b021
  · simpa using b022
  · simpa using b023
  · simpa using b024
  · simpa using b030
  · simpa using b031
  · simpa using b032
  · simpa using b033
  · simpa using b034
  · simpa using b040
  · simpa using b041
  · simpa using b042
  · simpa using b043
  · simpa using b044
  · simpa using b100
  · simpa using b101
  · simpa using b102
  · simpa using b103
  · simpa using b104
  · simpa using b110
  · simpa using b111
  · simpa using b112
  · simpa using b113
  · simpa using b114
  · simpa using b120
  · simpa using b121
  · simpa using b122
  · simpa using b123
  · simpa using b124
  · simpa using b130
  · simpa using b131
  · simpa using b132
  · simpa using b133
  · simpa using b134
  · simpa using b140
  · simpa using b141
  · simpa using b142
  · simpa using b143
  · simpa using b144

theorem missing_summands : ∀ n ∈ ([1366,1398] : List ℕ), Pandigital n ∧
    ¬ ∃ w < 3125, Pandigital w ∧ Pandigital (n + w) := by
  intro n hn
  have hn' : n = 1366 ∨ n = 1398 := by simpa using hn
  constructor
  · rcases hn' with rfl | rfl <;> decide
  rintro ⟨w, hw, hpan, hsum⟩
  let i : Fin 5 := ⟨w / 625, by omega⟩
  let j : Fin 5 := ⟨(w % 625) / 125, by omega⟩
  let k : Fin 125 := ⟨w % 125, Nat.mod_lt _ (by decide)⟩
  have h : 625 * i.val + 125 * j.val + k.val = w := by dsimp [i,j,k]; omega
  rcases hn' with rfl | rfl
  · exact noPairBlocks 0 i j k (by simpa [h] using And.intro hpan hsum)
  · exact noPairBlocks 1 i j k (by simpa [h] using And.intro hpan hsum)

set_option maxRecDepth 4000 in
private theorem positive00 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (0) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive01 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (125) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive02 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (250) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive03 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (375) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive04 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (500) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive10 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (625) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2778,0,0,0,2766,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2758,0,0,0,0,0,0,0,2766,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2710,0,0,0,2702,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive11 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (750) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive12 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (875) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2678,0,0,0,2566,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2538,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2642,0,0,0,0,0,0,0,2586,0,0,0,0,0,0,0,0,0,0,0,2582,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive13 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1000) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,2430,0,0,0,0,0,0,0,2426,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2410,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2402,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2386,0,0,0,0,0,0,0,2382,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive14 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1125) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,2426,0,0,0,2430,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2386,0,0,0,0,0,0,0,0,0,0,0,2382,0,0,0,0,0,0,0,0,0,0,0,2410,0,0,0,0,0,0,0,2402,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive20 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1250) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2154,0,0,0,2146,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2110,0,0,0,0,0,0,0,0,0,0,0,2102,0,0,0,0,0,0,0,0,0,0,0,2134,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive21 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1375) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2054,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2110,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2022,0,0,0,0,0,0,0,1986,0,0,0,0,0,0,0,0,0,0,0,1982,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive22 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1500) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive23 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1625) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,1830,0,0,0,0,0,0,0,0,0,0,0,1826,0,0,0,0,0,0,0,1790,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1778,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1766,0,0,0,1758,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive24 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1750) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,1730,0,0,0,0,0,0,0,1726,0,0,0,0,0,0,0,0,0,0,0,1670,0,0,0,0,0,0,0,0,0,0,0,1654,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1646,0,0,0,1634,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive30 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (1875) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1778,0,0,0,0,0,0,0,1766,0,0,0,0,0,0,0,0,0,0,0,1758,0,0,0,0,0,0,0,0,0,0,0,1766,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1490,0,0,0,1478,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive31 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2000) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1478,0,0,0,0,0,0,0,1470,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1394,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1394,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1346,0,0,0,0,0,0,0,1334,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive32 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2125) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,1358,0,0,0,0,0,0,0,0,0,0,0,1298,0,0,0,0,0,0,0,1294,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1294,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1346,0,0,0,1334,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive33 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2250) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive34 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2375) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,1110,0,0,0,1102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1070,0,0,0,0,0,0,0,1054,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1022,0,0,0,1014,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive40 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2500) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,954,0,0,0,1022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1014,0,0,0,0,0,0,0,898,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,990,0,0,0,978,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive41 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2625) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,1054,0,0,0,970,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,894,0,0,0,0,0,0,0,0,0,0,0,1022,0,0,0,0,0,0,0,0,0,0,0,742,0,0,0,0,0,0,0,738,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive42 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2750) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,0,714,0,0,0,0,0,0,0,698,0,0,0,0,0,0,0,0,0,0,0,694,0,0,0,0,0,0,0,0,0,0,0,698,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,738,0,0,0,742,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive43 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (2875) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[0,0,0,0,0,0,0,1766,0,0,0,1758,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1826,0,0,0,0,0,0,0,1830,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1778,0,0,0,1790,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], ?_⟩
  decide

set_option maxRecDepth 4000 in
private theorem positive44 : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (3000) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  refine ⟨[], ?_⟩
  decide

private theorem findBlock (i j : Fin 5) : ∃ v : List ℕ, ∀ k : Fin 125,
    let n := (625 * i.val + 125 * j.val) + k.val
    (Pandigital n ∧ n ≠ 1366 ∧ n ≠ 1398) →
      v[k.val]?.getD 0 < 3125 ∧ Pandigital (v[k.val]?.getD 0) ∧
      Pandigital (n + v[k.val]?.getD 0) := by
  fin_cases i <;> fin_cases j
  · simpa using positive00
  · simpa using positive01
  · simpa using positive02
  · simpa using positive03
  · simpa using positive04
  · simpa using positive10
  · simpa using positive11
  · simpa using positive12
  · simpa using positive13
  · simpa using positive14
  · simpa using positive20
  · simpa using positive21
  · simpa using positive22
  · simpa using positive23
  · simpa using positive24
  · simpa using positive30
  · simpa using positive31
  · simpa using positive32
  · simpa using positive33
  · simpa using positive34
  · simpa using positive40
  · simpa using positive41
  · simpa using positive42
  · simpa using positive43
  · simpa using positive44

theorem exact_exceptions (n : ℕ) (hn : n < 3125) (hp : Pandigital n) :
    (¬ ∃ w < 3125, Pandigital w ∧ Pandigital (n + w)) ↔ n = 1366 ∨ n = 1398 := by
  constructor
  · intro h
    by_contra! hex
    let i : Fin 5 := ⟨n / 625, by omega⟩
    let j : Fin 5 := ⟨(n % 625) / 125, by omega⟩
    let k : Fin 125 := ⟨n % 125, Nat.mod_lt _ (by decide)⟩
    have hs : 625 * i.val + 125 * j.val + k.val = n := by dsimp [i,j,k]; omega
    obtain ⟨v, hv⟩ := findBlock i j
    have hdata := hv k
    rw [hs] at hdata
    exact h ⟨_, hdata ⟨hp, hex⟩⟩
  · intro h
    exact (missing_summands n (by simpa using h)).2

#print axioms exact_exceptions


end BaseFive
