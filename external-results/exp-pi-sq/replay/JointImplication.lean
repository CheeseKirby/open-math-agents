import FormalConjectures.Wikipedia.Transcendental

/-! Matching the exact target at google-deepmind/formal-conjectures 9097e2f.
The premise is the type-0 instance of the independently checked external theorem. -/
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
    refine ⟨Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp ((isUnit_iff_ne_zero.mpr hx).pow n)), ?_⟩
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

theorem ExpPiSq.pinned
    (logs : ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ) :
    type_of% @Transcendental.exp_pow_pi_sq_transcendental := by
  exact ExpPiSq.exp_power_of_logs logs Real.pi_ne_zero
    (by rw [Complex.exp_pi_mul_I]; exact neg_mem (one_mem _)) (by decide)


-- Same type as the pinned challenge, checked by reflexivity against an independent expression.
def ExpPiSq.goal : Prop := Transcendental ℚ (Real.exp (Real.pi ^ 2))
example : ExpPiSq.goal = type_of% @Transcendental.exp_pow_pi_sq_transcendental := rfl

#print axioms ExpPiSq.pinned
