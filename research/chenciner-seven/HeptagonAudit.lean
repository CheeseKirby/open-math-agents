import Mathlib

/-!
# A labelling test for the seven-body problem

Statement under review: https://github.com/lefttosolve2/open-math-agents/pull/238773
Physical question: https://lefttosolve.com/physics/p/centered-cocircular-central-configurations-seven-bodies

We check the fixed-order claim from the proposed statement in real coordinates.
A clockwise regular heptagon with unit masses satisfies all of the force equations.
Its labels must be permuted to recover the indicated counterclockwise order.
This does not refute the physical uniqueness assertion.
-/

noncomputable section
namespace HeptagonAudit
open scoped ComplexConjugate
open Finset

abbrev Body := Fin 7
abbrev Pt := ℝ × ℝ

def nrm (p : Pt) := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

def Central (m : Body → ℝ) (q : Body → Pt) : Prop :=
  (∀ i, 0 < m i) ∧
  (∀ i j, i ≠ j → q i ≠ q j) ∧
  (∀ i, nrm (q i) = 1) ∧
  (∑ i, m i • q i = 0) ∧
  (∃ lam : ℝ, ∀ i : Body,
    ∑ j ∈ univ.erase i, (m j / (nrm (q j - q i)) ^ 3) • (q j - q i) = (-lam) • q i)

def vertex (θ : ℝ) (i : Body) : Pt :=
  (Real.cos (θ + 2 * Real.pi * (i.val : ℝ) / 7),
   Real.sin (θ + 2 * Real.pi * (i.val : ℝ) / 7))

def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

lemma primitive : IsPrimitiveRoot ζ 7 := by
  simpa [ζ] using Complex.isPrimitiveRoot_exp 7 (by decide)

def w (i : Body) : ℂ := ζ ^ (-i).val

lemma w_inj : Function.Injective w := by
  intro i j hij
  exact neg_injective (Fin.ext (primitive.pow_inj (-i).isLt (-j).isLt hij))

@[simp] lemma w_zero : w 0 = 1 := by simp [w]

lemma w_add (i j : Body) : w (i + j) = w i * w j := by
  have h (k : ℕ) : ζ ^ (k % 7) = ζ ^ k := by
    simpa only [← primitive.eq_orderOf] using pow_mod_orderOf ζ k
  rw [w, neg_add, Fin.val_add, h, pow_add]
  rfl

lemma ray (i : Body) :
    w (-i) = Complex.exp ((↑(2 * Real.pi * (i.val : ℝ) / 7) : ℂ) * Complex.I) := by
  rw [w, neg_neg, ζ, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

@[simp] lemma w_norm (i : Body) : ‖w i‖ = 1 := by
  have h := ray (-i)
  rw [neg_neg] at h
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma w_conj (i : Body) : conj (w i) = w (-i) := by
  have hn : w i ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply mul_left_cancel₀ hn
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, w_norm, ← w_add]
  simp

lemma balanced : ∑ i, w i = 0 := by
  have h : w 1 * (∑ i, w i) = ∑ i, w i := by
    rw [mul_sum]
    simp_rw [← w_add]
    exact Equiv.sum_comp (Equiv.addLeft (1 : Body)) w
  have hne : w 1 ≠ 1 := by
    rw [← w_zero]
    exact w_inj.ne (by decide)
  exact (mul_eq_zero.mp (show (w 1 - 1) * (∑ i, w i) = 0 by
    rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hne)

def term (z : ℂ) : ℂ := (1 / ‖z - 1‖ ^ 3 : ℝ) • (z - 1)
def force : ℂ := ∑ j, term (w j)

lemma force_real : (force.re : ℂ) = force := by
  apply Complex.conj_eq_iff_re.mp
  unfold force
  rw [map_sum]
  have hc (j : Body) : conj (term (w j)) = term (w (-j)) := by
    have he : ‖w (-j) - 1‖ = ‖w j - 1‖ := by
      simpa only [map_sub, map_one, w_conj] using Complex.norm_conj (w j - 1)
    simp only [term, Complex.real_smul, map_mul, Complex.conj_ofReal,
      map_sub, map_one, w_conj, he]
  simp_rw [hc]
  exact Equiv.sum_comp (Equiv.neg Body) (fun k => term (w k))

/-- Reindex the six interactions by the offset from the body of interest. -/
lemma force_at (i : Body) :
    ∑ j ∈ univ.erase i, (1 / ‖w j - w i‖ ^ 3 : ℝ) • (w j - w i) =
      force.re • w i := by
  let T : Body → ℂ := fun j => (1 / ‖w j - w i‖ ^ 3 : ℝ) • (w j - w i)
  have h (k : Body) : T (i + k) = term (w k) * w i := by
    have e : w (i + k) - w i = (w k - 1) * w i := by rw [w_add]; ring
    dsimp only [T, term]
    rw [e, norm_mul, w_norm, mul_one, smul_mul_assoc]
  change ∑ j ∈ univ.erase i, T j = _
  rw [sum_erase_eq_sub (mem_univ i), show T i = 0 by simp [T], sub_zero,
    ← Equiv.sum_comp (Equiv.addLeft i) T, Complex.real_smul, force_real, force, sum_mul]
  exact sum_congr rfl fun k _ => h k

def q (i : Body) : Pt := Complex.equivRealProdLm (w i)

lemma norm_pair (z : ℂ) : nrm (Complex.equivRealProdLm z) = ‖z‖ := by
  change Real.sqrt (z.re ^ 2 + z.im ^ 2) = _
  rw [Complex.norm_def, Complex.normSq_apply, sq, sq]

theorem example_central : Central (fun _ => 1) q := by
  refine ⟨fun _ => one_pos, ?_, ?_, ?_, -force.re, ?_⟩
  · exact fun _ _ h => Complex.equivRealProdLm.injective.ne (w_inj.ne h)
  · intro i
    rw [q, norm_pair, w_norm]
  · simp only [one_smul, q, ← map_sum, balanced, map_zero]
  · intro i
    have d (j : Body) : nrm (q j - q i) = ‖w j - w i‖ := by
      rw [q, q, ← map_sub, norm_pair]
    simp only [d, neg_neg]
    simpa only [map_sum, map_smul, map_sub, q] using
      congrArg Complex.equivRealProdLm (force_at i)

theorem reverse_labels (k : Body) : q ((Equiv.neg Body) k) = vertex 0 k := by
  change ((w (-k)).re, (w (-k)).im) = _
  rw [ray, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [vertex, zero_add]

theorem no_fixed_order : ¬ ∃ θ : ℝ, ∀ i, q i = vertex θ i := by
  rintro ⟨θ, h⟩
  have c := congrArg Prod.fst (h 0)
  have s := congrArg Prod.snd (h 0)
  change (w 0).re = Real.cos _ at c
  change (w 0).im = Real.sin _ at s
  simp at c s
  have t := congrArg Prod.snd (h 1)
  change (w 1).im = Real.sin (θ + 2 * Real.pi * ((1 : Body).val : ℝ) / 7) at t
  have hc : w 1 = conj (w (-1)) := by rw [w_conj, neg_neg]
  rw [hc, ray, Complex.conj_im, Complex.exp_ofReal_mul_I_im, Real.sin_add] at t
  have pos : 0 < Real.sin (2 * Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  norm_num [← c, ← s] at t
  linarith

/-- The proposed fixed-order universal assertion is false. -/
theorem fixed_order_false :
    ¬ (∀ (m : Body → ℝ) (x : Body → Pt), Central m x →
      ∃ θ : ℝ, (∀ i, x i = vertex θ i) ∧ (∀ i, m i = m 0)) := by
  intro claim
  obtain ⟨θ, h, _⟩ := claim _ _ example_central
  exact no_fixed_order ⟨θ, h⟩

end HeptagonAudit
end

#print axioms HeptagonAudit.example_central
#print axioms HeptagonAudit.reverse_labels
#print axioms HeptagonAudit.fixed_order_false
