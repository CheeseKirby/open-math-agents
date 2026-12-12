import Mathlib

/-!
# A telescoping estimate for the Newtonian comparison kernel

Reference: Chih-Yao Wu, *Rigidity of Newtonian Centered Co-Circular Central
Configurations*, hexagon:2610.00526v1, equations (28), (31)–(36).

The scalar estimate below uses a rational identity at every positive index.
The series converges by a finite telescoping bound. The last theorem states
explicitly which inputs from the analytic part of the paper it requires.
This file only treats that scalar step of the rigidity argument.
-/

namespace Chenciner7.Newtonian

noncomputable section

def g (t : ℝ) : ℝ := (3 * t + 4) / (4 * t ^ 2 * (t + 1) ^ 2)

def increment (b j : ℝ) : ℝ := b * g (j * b) - g j

/-- Index zero corresponds to the first positive lattice point. -/
def term (b : ℝ) (k : ℕ) : ℝ := increment b ((k : ℝ) + 1)

/-- Subtract the value at one in equation (33). -/
def lineValue (b : ℝ) : ℝ := (∑' k : ℕ, term b k) - 3 / 2 * (1 - b)

/-- Bridge to (33). Here T is the constant left sum, U and V are the
weighted right sums at b and at one, respectively. -/
theorem line_identity {b T U V : ℝ}
    (hU : HasSum (fun k : ℕ => b * g (((k : ℝ) + 1) * b)) U)
    (hV : HasSum (fun k : ℕ => g ((k : ℝ) + 1)) V)
    (hOne : T + V - 9 / 4 + 3 / 2 = 0) :
    T + U - 9 / 4 + 3 / 2 * b = lineValue b := by
  have hs : HasSum (term b) (U - V) := hU.sub hV
  unfold lineValue
  rw [hs.tsum_eq]
  linarith

/-- The exact difference between the telescoping majorant and the summand. -/
theorem remainder_identity {b j : ℝ} (hb : 0 < b) (hj : 0 < j) :
    (1 - b) / b * (1 / j ^ 2 - 1 / (j + 1) ^ 2) - increment b j =
      (1 - b) * (b * (5 * b - 3) * j + (6 * b - 4)) /
        (4 * b * (j * b + 1) ^ 2 * (j + 1) ^ 2) := by
  unfold increment g
  field_simp
  ring

theorem increment_nonneg {b j : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hj : 0 < j) :
    0 ≤ increment b j := by
  have h : increment b j =
      (1 - b) * (3 * b * (1 + b) * j ^ 3 + (4 * b ^ 2 + 10 * b + 4) * j ^ 2 +
        8 * (1 + b) * j + 4) / (4 * b * j ^ 2 * (j * b + 1) ^ 2 * (j + 1) ^ 2) := by
    unfold increment g
    field_simp
    ring
  rw [h]
  have h0 : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  positivity

theorem increment_le {b j : ℝ} (hb : 2 / 3 ≤ b) (hb1 : b ≤ 1) (hj : 0 < j) :
    increment b j ≤ (1 - b) / b * (1 / j ^ 2 - 1 / (j + 1) ^ 2) := by
  have hp : 0 < b := by linarith
  have h0 : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  have h5 : 0 < 5 * b - 3 := by linarith
  have h6 : 0 ≤ 6 * b - 4 := by linarith
  apply sub_nonneg.mp
  rw [remainder_identity hp hj]
  positivity

/-- Exact endpoint retained for every finite partial sum. -/
theorem partial_bound {b : ℝ} (hb : 2 / 3 ≤ b) (hb1 : b ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, term b k ≤
      (1 - b) / b * (1 - 1 / ((N : ℝ) + 1) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : 0 < (N : ℝ) + 1 := by positivity
    exact (add_le_add ih (increment_le hb hb1 h)).trans_eq (by ring)

theorem partial_uniform {b : ℝ} (hb : 2 / 3 ≤ b) (hb1 : b ≤ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, term b k ≤ (1 - b) / b := by
  have hp : 0 < b := by linarith
  have hc : 0 ≤ (1 - b) / b := div_nonneg (sub_nonneg.mpr hb1) hp.le
  exact (partial_bound hb hb1 N).trans
    (mul_le_of_le_one_right hc (sub_le_self _ (by positivity)))

theorem summable_term {b : ℝ} (hb : 2 / 3 ≤ b) (hb1 : b ≤ 1) :
    Summable (term b) := by
  have hp : 0 < b := by linarith
  exact summable_of_sum_range_le
    (fun _ => increment_nonneg hp hb1 (by positivity)) (partial_uniform hb hb1)

theorem series_bound {b : ℝ} (hb : 2 / 3 ≤ b) (hb1 : b ≤ 1) :
    ∑' k : ℕ, term b k ≤ (1 - b) / b :=
  (summable_term hb hb1).tsum_le_of_sum_range_le (partial_uniform hb hb1)

theorem line_nonpos {b : ℝ} (hb : 2 / 3 ≤ b) (hb1 : b ≤ 1) :
    lineValue b ≤ 0 := by
  unfold lineValue
  apply sub_nonpos.mpr
  refine (series_bound hb hb1).trans ((div_le_iff₀ (by linarith : 0 < b)).mpr ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb1)]

/-- A quantitative bound on the interval selected by equation (26). -/
theorem line_bound {b : ℝ} (hb : 7 / 10 ≤ b) (hb1 : b ≤ 1) :
    lineValue b ≤ -(1 - b) / 14 := by
  have hp : 0 < b := by linarith
  have h : (1 - b) / b ≤ 10 / 7 * (1 - b) := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb1)]
  unfold lineValue
  linarith [(series_bound (by linarith : 2 / 3 ≤ b) hb1).trans h]

/-- The difference of the two correction integrands in (35) has the sign
of p_A. Here this is expressed before multiplication by the positive weight. -/
theorem integrand_gap {s : ℝ} (hs : 0 < s) :
    s * Real.exp (-s) < 1 - Real.exp (-s) := by
  have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hs.ne') (Real.exp_pos (-s))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

/-- Analytic inputs from (35)–(36): δD dominates the positive δU,
H decreases, and the difference of the comparison functions has been
evaluated relative to b = 1. No derivative or truncation is required. -/
theorem periodic_negative {b FL Hb H1 δU δD : ℝ}
    (hb : 2 / 3 ≤ b) (hb1 : b < 1)
    (hU : 0 < δU) (hD : δU ≤ δD) (hH : H1 ≤ Hb)
    (hDiff : FL - lineValue b = H1 - Hb + (1 - b) * (δU - 5 * δD) / 4) :
    FL < 0 := by
  have hcorr := mul_neg_of_pos_of_neg (sub_pos.mpr hb1)
    (by linarith : δU - 5 * δD < 0)
  linarith [line_nonpos hb hb1.le]

/-! ## Integral comparisons in equations (35) and (36) -/

open MeasureTheory

def imageWeight (L s : ℝ) : ℝ := 2 / (Real.exp (L * s) + 1)

def uIntegrand (L s : ℝ) : ℝ := imageWeight L s * (s * Real.exp (-s))

def dIntegrand (L s : ℝ) : ℝ := imageWeight L s * (1 - Real.exp (-s))

/-- The density p_B − p_A / 4 before insertion of the image weight. -/
def pg (s : ℝ) : ℝ :=
  (s - 1 + Real.exp (-s)) - (1 - (1 + s) * Real.exp (-s)) / 4

def hIntegrand (L b s : ℝ) : ℝ :=
  imageWeight L s * pg s * (b / (Real.exp (b * s) - 1))

theorem imageWeight_pos (L s : ℝ) : 0 < imageWeight L s := by
  unfold imageWeight
  positivity

/-- For s ≤ 2, square the tangent estimate at −s/2. The remaining
polynomial after clearing denominators is s²(s+1). -/
theorem pg_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ pg s := by
  unfold pg
  by_cases h : s ≤ 2
  · have ht : 1 - s / 2 ≤ Real.exp (-(s / 2)) := by
      linarith [Real.add_one_le_exp (-(s / 2))]
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s / 2) ht 2
    rw [pow_two (Real.exp _), ← Real.exp_add, show -(s / 2) + -(s / 2) = -s by ring] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 5 + s)
    nlinarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ s + 1)]
  · have hp := mul_pos (by linarith : 0 < 5 + s) (Real.exp_pos (-s))
    linarith

/-- Convexity on the segment from 0 to s directly compares H at b and 1. -/
theorem geometric_factor {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (hb1 : b ≤ 1) :
    1 / (Real.exp s - 1) ≤ b / (Real.exp (b * s) - 1) := by
  have hc := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (0 : ℝ))
    hb.le (sub_nonneg.mpr hb1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  have h1 : 0 < Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have h2 : 0 < Real.exp (b * s) - 1 := by
    linarith [Real.add_one_le_exp (b * s), mul_pos hb hs]
  apply (div_le_div_iff₀ h1 h2).mpr
  linarith

theorem compare_corrections {L : ℝ}
    (hu : IntegrableOn (uIntegrand L) (Set.Ioi 0))
    (hd : IntegrableOn (dIntegrand L) (Set.Ioi 0)) :
    (0 < ∫ s in Set.Ioi (0 : ℝ), uIntegrand L s) ∧
    (∫ s in Set.Ioi (0 : ℝ), uIntegrand L s) ≤
      ∫ s in Set.Ioi (0 : ℝ), dIntegrand L s := by
  have hp : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < uIntegrand L s := fun s hs =>
    mul_pos (imageWeight_pos L s) (mul_pos hs (Real.exp_pos _))
  constructor
  · have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] uIntegrand L :=
      (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun s hs => (hp s hs).le)
    apply (setIntegral_pos_iff_support_of_nonneg_ae hae hu).mpr
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (uIntegrand L) ∩ Set.Ioi 0 :=
      fun s hs => ⟨(hp s hs).ne', hs⟩
    exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi) (measure_mono hsub)
  · apply setIntegral_mono_on hu hd measurableSet_Ioi
    intro s hs
    exact mul_le_mul_of_nonneg_left (integrand_gap hs).le (imageWeight_pos L s).le

theorem compare_images {L b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (h1 : IntegrableOn (hIntegrand L 1) (Set.Ioi 0))
    (hB : IntegrableOn (hIntegrand L b) (Set.Ioi 0)) :
    (∫ s in Set.Ioi (0 : ℝ), hIntegrand L 1 s) ≤
      ∫ s in Set.Ioi (0 : ℝ), hIntegrand L b s := by
  apply setIntegral_mono_on h1 hB measurableSet_Ioi
  intro s hs
  unfold hIntegrand
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (geometric_factor hs hb hb1)
    (mul_nonneg (imageWeight_pos L s).le (pg_nonneg hs))

/-- Every correction integrand is bounded by the same exponential envelope. -/
theorem integrable_of_image_bound {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Measurable f) (hbound : ∀ s : ℝ, 0 < s → 0 ≤ f s ∧ f s ≤ imageWeight L s) :
    IntegrableOn f (Set.Ioi 0) := by
  have hmajor : IntegrableOn (fun s : ℝ => 2 * Real.exp (-L * s)) (Set.Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hL) 0) 2
  apply Integrable.mono' hmajor hf.aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  refine Filter.Eventually.of_forall fun s hs => ?_
  obtain ⟨hn, hb⟩ := hbound s hs
  rw [Real.norm_of_nonneg hn]
  refine hb.trans ?_
  unfold imageWeight
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (by linarith)

theorem integral_u_exists {L : ℝ} (hL : 0 < L) :
    IntegrableOn (uIntegrand L) (Set.Ioi 0) := by
  apply integrable_of_image_bound hL (by unfold uIntegrand imageWeight; fun_prop)
  intro s hs
  unfold uIntegrand
  refine ⟨(mul_pos (imageWeight_pos L s) (mul_pos hs (Real.exp_pos _))).le,
    mul_le_of_le_one_right (imageWeight_pos L s).le ?_⟩
  linarith [integrand_gap hs, Real.exp_pos (-s)]

theorem integral_d_exists {L : ℝ} (hL : 0 < L) :
    IntegrableOn (dIntegrand L) (Set.Ioi 0) := by
  apply integrable_of_image_bound hL (by unfold dIntegrand imageWeight; fun_prop)
  intro s hs
  unfold dIntegrand
  have hp := (mul_pos hs (Real.exp_pos (-s))).trans (integrand_gap hs)
  exact ⟨(mul_pos (imageWeight_pos L s) hp).le,
    mul_le_of_le_one_right (imageWeight_pos L s).le (sub_le_self _ (Real.exp_pos _).le)⟩

theorem integral_h_exists {L b : ℝ} (hL : 0 < L) (hb : 0 < b) :
    IntegrableOn (hIntegrand L b) (Set.Ioi 0) := by
  apply integrable_of_image_bound hL (by unfold hIntegrand imageWeight pg; fun_prop)
  intro s hs
  have he : 0 < Real.exp (b * s) - 1 := by
    linarith [Real.add_one_le_exp (b * s), mul_pos hb hs]
  have hg : pg s ≤ s := by
    unfold pg
    linarith [integrand_gap hs, mul_pos hs (Real.exp_pos (-s))]
  unfold hIntegrand
  rw [mul_assoc]
  refine ⟨mul_nonneg (imageWeight_pos L s).le
    (mul_nonneg (pg_nonneg hs) (div_nonneg hb.le he.le)),
    mul_le_of_le_one_right (imageWeight_pos L s).le ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ he).mpr
  linarith [mul_le_mul_of_nonneg_right hg hb.le, Real.add_one_le_exp (b * s)]

/-- Subtraction at one eliminates the constant left sum in (31) and (33). -/
def correction (L b : ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), hIntegrand L 1 s) -
  (∫ s in Set.Ioi (0 : ℝ), hIntegrand L b s) +
  (1 - b) * ((∫ s in Set.Ioi (0 : ℝ), uIntegrand L s) -
    5 * (∫ s in Set.Ioi (0 : ℝ), dIntegrand L s)) / 4

theorem correction_nonpos {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (hb1 : b ≤ 1) :
    correction L b ≤ 0 := by
  obtain ⟨hU, hD⟩ := compare_corrections (integral_u_exists hL) (integral_d_exists hL)
  have hH := compare_images hb hb1 (integral_h_exists hL zero_lt_one) (integral_h_exists hL hb)
  unfold correction
  refine add_nonpos (sub_nonpos.mpr hH) (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb1) ?_) (by norm_num))
  linarith

/-- The analytic input is the exact difference representation from (35)–(36),
with F_L(1) = F(1) = 0 already used. All four integrals converge for L > 0. -/
theorem scalar_exclusion {L b FL : ℝ} (hL : 0 < L) (hb : 2 / 3 ≤ b) (hb1 : b < 1)
    (hDiff : FL - lineValue b = correction L b) : FL < 0 := by
  have hp : 0 < b := by linarith
  obtain ⟨hU, hD⟩ := compare_corrections (integral_u_exists hL) (integral_d_exists hL)
  exact periodic_negative hb hb1 hU hD
    (compare_images hp hb1.le (integral_h_exists hL zero_lt_one)
      (integral_h_exists hL hp)) hDiff

/-- Quantitative periodic bound on the original interval, including b = 1. -/
theorem periodic_bound {L b FL : ℝ} (hL : 0 < L) (hb : 7 / 10 ≤ b) (hb1 : b ≤ 1)
    (hDiff : FL - lineValue b = correction L b) : FL ≤ -(1 - b) / 14 := by
  have hc := correction_nonpos hL (by linarith : 0 < b) hb1
  linarith [line_bound hb hb1]

end

end Chenciner7.Newtonian

#print axioms Chenciner7.Newtonian.line_identity
#print axioms Chenciner7.Newtonian.line_bound
#print axioms Chenciner7.Newtonian.scalar_exclusion
#print axioms Chenciner7.Newtonian.periodic_bound
