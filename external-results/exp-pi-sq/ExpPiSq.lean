import Mathlib
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

/-! Transcendence of exp (π²), with a generalization to all positive powers.
Requires openai/math commit 0a7d702ba75db81ba09de7600adeefcd637588c1 (Lean 4.34.1).
The external import provides a proof of the logarithm theorem. -/
open Complex MvPolynomial
attribute [-instance] instCommCStarAlgebraComplex
local notation "ℚ̄" => algebraicClosure ℚ ℂ

namespace ExpPiSq

/-- A nonzero real x with algebraic exp(i x) has transcendental exp(x^n)
for every positive integer n, given the complex logarithm theorem. -/
theorem exp_power_of_logs
    (logs : ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ)
    {x : ℝ} (hx : x ≠ 0) (he : Complex.exp ((x : ℂ) * I) ∈ ℚ̄)
    {n : ℕ} (hn : n ≠ 0) :
    Transcendental ℚ (Real.exp (x ^ n)) := by
  intro ha
  let z : Fin 2 → ℂ := ![(x : ℂ) * I, (↑(x ^ n) : ℂ)]
  have hExp : ∀ i, Complex.exp (z i) ∈ ℚ̄ := by
    intro i
    fin_cases i
    · exact he
    · change Complex.exp (↑(x ^ n) : ℂ) ∈ ℚ̄
      rw [← Complex.ofReal_exp, mem_algebraicClosure_iff]
      exact ha.algebraMap
  have hLin : LinearIndependent ℚ z := by
    rw [linearIndependent_fin2]
    refine ⟨Complex.ofReal_ne_zero.mpr (pow_ne_zero n hx), ?_⟩
    intro q hq
    change q • (↑(x ^ n) : ℂ) = (x : ℂ) * I at hq
    have hi := congrArg Complex.im hq
    rw [im_qsmul, ofReal_im, smul_zero, mul_I_im, ofReal_re] at hi
    exact hx hi.symm
  -- An algebraically independent pair cannot satisfy Y² = (-X²)^n.
  have eq : (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ̄) = (-(X 0 ^ 2)) ^ n := by
    apply algebraicIndependent_iff_injective_aeval.mp (logs _ z hExp hLin)
    rw [map_pow, aeval_X, map_pow, map_neg, map_pow, aeval_X]
    change (↑(x ^ n) : ℂ) ^ 2 = (-(((x : ℂ) * I) ^ 2)) ^ n
    rw [ofReal_pow, mul_pow, I_sq, mul_neg_one, neg_neg, pow_right_comm]
  have bad := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ̄)) eq
  simp [hn] at bad

end ExpPiSq

theorem ExpPiSq.exp_pi_power {n : ℕ} (hn : n ≠ 0) :
    Transcendental ℚ (Real.exp (Real.pi ^ n)) :=
  ExpPiSq.exp_power_of_logs
    OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms.{0}
    Real.pi_ne_zero (by rw [Complex.exp_pi_mul_I]; exact neg_mem (one_mem _)) hn

theorem Transcendental.exp_pow_pi_sq_transcendental :
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) :=
  ExpPiSq.exp_pi_power (n := 2) (by decide)

#print axioms Transcendental.exp_pow_pi_sq_transcendental
