import OMAStatements.S_mo_107984
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Int

-- Problem: Low Dimensional Spin Manifolds
-- Credit: @CheeseKirby

/-!
The registered target is the fixed-space calculation for the full spin
representation. Parallel sections are determined by their value at a point:
a holonomy-invariant value extends by parallel transport, independently of
the path. In Euclidean dimensions 2 and 3 the holonomy acts through SU(2)
(the diagonal circle in dimension 2). The empty family is allowed below.

The extra lemmas make the conventions and the Lorentzian realizations
explicit. For the two quotients in the question we use even products of
unit vectors covering the full SO, as in Witt, arXiv:math/0411396, §3.
See also Ivashchuk, arXiv:1503.03908, pp. 2-3, for the examples. In a
parallel frame upstairs, sections downstairs are equivariant functions.
These quotients reverse time. For the time-oriented convention we give
the boost obstruction and a different compact three-dimensional example,
using the SL(2,R) action on symmetric matrices.

The geometric identifications of spin groups and the general holonomy
principle are background here. The code verifies their concrete models.
-/

namespace MO107984

open Matrix
open scoped ComplexOrder

/-- In rank two the sum of the matrix and its adjoint is scalar.
A fixed vector determines this scalar without choosing an eigenbasis. -/
theorem rigidity (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hu : g.conjTranspose * g = 1) (hd : g.det = 1)
    (hv : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ g.mulVec v = v) : g = 1 := by
  obtain ⟨v, hn, h⟩ := hv
  have ha : g.conjTranspose = g.adjugate := by
    calc
      _ = g.conjTranspose * (g * g.adjugate) := by rw [mul_adjugate, hd, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, hu, one_mul]
  have hk : g.conjTranspose.mulVec v = v := by
    calc
      _ = g.conjTranspose.mulVec (g.mulVec v) := by rw [h]
      _ = _ := by rw [mulVec_mulVec, hu, one_mulVec]
  let t := g 0 0 + g 1 1
  have ht : g.conjTranspose + g = t • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [ha, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t, add_comm]
  have hs : (t - 2) • v = 0 := by
    rw [sub_smul, two_smul, sub_eq_zero]
    have htv := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.mulVec v) ht
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hk, h] using htv.symm
  have htwo := sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hn)
  rw [htwo, two_smul] at ht
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, hu, mul_one, one_mul,
    show g.conjTranspose = 1 + 1 - g from eq_sub_of_add_eq ht]
  abel

/-- Clifford multiplication for signature (-,+,+), with c(v)^2 = -q(v).
Putting z = 0 restricts the same model to signature (-,+). -/
noncomputable def cliff (t x z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * z, (t : ℂ) - x; (t : ℂ) + x, -Complex.I * z]

noncomputable def spinJ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

theorem cliff_square (t x z : ℝ) :
    cliff t x z * cliff t x z =
    (((t : ℂ)^2 - x^2 - z^2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliff, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]
  all_goals ring

/-- The product of the timelike and first spacelike Clifford generators
lifts the derivative of the involution. It belongs to the even products
covering the full special orthogonal group, including time reversal. -/
theorem spin_lift :
    cliff 1 0 0 * cliff 0 1 0 = spinJ ∧
    spinJ * spinJ = 1 ∧
    (∀ t x z, spinJ * cliff t x z * spinJ = cliff (-t) (-x) z) ∧
    (∀ s t : ℂ, spinJ.mulVec ![s, t] = ![s, -t]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cliff, spinJ, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [spinJ]
  · intro t x z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cliff, spinJ] <;> ring
  · intro s t
    ext i
    fin_cases i <;> simp [spinJ, Matrix.mulVec_diagonal]

abbrev Plane := ↥({0}ᶜ : Set (ℝ × ℝ))

def antipode (p : Plane) : Plane := ⟨-p.val, neg_ne_zero.mpr p.property⟩

def antipode3 (p : Plane × ℝ) : Plane × ℝ := (antipode p.1, p.2)

instance planeConnected : ConnectedSpace Plane := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_compl_singleton_of_one_lt_rank
  simp [one_add_one_eq_two]

theorem antipode_involutive : Function.Involutive antipode := by
  intro p
  exact Subtype.ext (neg_neg p.val)

theorem antipode3_involutive : Function.Involutive antipode3 := by
  intro p
  exact Prod.ext (antipode_involutive p.1) rfl

theorem antipode_free (p : Plane) : antipode p ≠ p := by
  intro h
  have hh : -p.val = p.val := congrArg Subtype.val h
  exact p.property (neg_eq_self.mp hh)

theorem antipode3_free (p : Plane × ℝ) : antipode3 p ≠ p :=
  fun h => antipode_free p.1 (congrArg Prod.fst h)

theorem antipode_continuous : Continuous antipode :=
  continuous_subtype_val.neg.subtype_mk _

theorem antipode3_continuous : Continuous antipode3 :=
  (antipode_continuous.comp continuous_fst).prodMk continuous_snd

/-- On a flat cover in a fixed parallel frame, the parallel sections downstairs
are the locally constant spinors satisfying the lift's descent equation. -/
def descended {X : Type*} [TopologicalSpace X] (σ : X → X) :
    Submodule ℂ (X → ℂ × ℂ) where
  carrier := {f | IsLocallyConstant f ∧ ∀ p, f (σ p) = ((f p).1, -(f p).2)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ => by simp; rfl⟩
  add_mem' := by
    rintro f k ⟨hf, ef⟩ ⟨hk, ek⟩
    exact ⟨hf.add hk, fun p => by simp [ef p, ek p, add_comm]⟩
  smul_mem' := by
    rintro c f ⟨hf, ef⟩
    exact ⟨hf.comp (c • ·), fun p => by simp [ef p]⟩

theorem descended_one {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (σ : X → X) :
    Module.finrank ℂ (descended σ) = 1 := by
  obtain ⟨q⟩ := (inferInstance : Nonempty X)
  let e : X → ℂ × ℂ := fun _ => (1, 0)
  have he : e ∈ descended σ :=
    ⟨IsLocallyConstant.const (1, 0), fun _ => by simp [e]⟩
  have hspan : descended σ = Submodule.span ℂ {e} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
    intro f hf
    have hconst := hf.1.apply_eq_of_preconnectedSpace
    have heq := hf.2 q
    rw [hconst (σ q) q] at heq
    have hz : (f q).2 = 0 := neg_eq_self.mp (congrArg Prod.snd heq.symm)
    refine Submodule.mem_span_singleton.mpr ⟨(f q).1, ?_⟩
    funext p
    rw [hconst p q]
    apply Prod.ext <;> simp [e, hz]
  rw [hspan]
  apply finrank_span_singleton
  intro h
  simpa [e] using congrArg Prod.fst (congrFun h q)

theorem descent_plane : Module.finrank ℂ (descended antipode) = 1 :=
  descended_one antipode

theorem descent_product : Module.finrank ℂ (descended antipode3) = 1 :=
  descended_one antipode3

/-- The time component of a lifted timelike field would be nowhere
zero and odd, which is impossible on the connected punctured plane. -/
theorem antipode_time_zero (f : Plane → ℝ) (hf : Continuous f)
    (hodd : ∀ p, f (antipode p) = -f p) : ∃ p, f p = 0 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty Plane)
  rcases le_total (f p) 0 with h | h
  · exact intermediate_value_univ p (antipode p) hf
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h, by rw [hodd]; exact neg_nonneg.mpr h⟩)
  · exact intermediate_value_univ (antipode p) p hf
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [hodd]; exact neg_nonpos.mpr h, h⟩)

/-- On the product, the obstruction holds on every constant-height slice. -/
theorem antipode3_time_zero (f : Plane × ℝ → ℝ) (hf : Continuous f)
    (hodd : ∀ p, f (antipode3 p) = -f p) (z : ℝ) : ∃ p, f (p, z) = 0 :=
  antipode_time_zero (fun p => f (p, z))
    (hf.comp (continuous_id.prodMk continuous_const)) (fun p => hodd (p, z))

/-- A time-oriented two-dimensional spin holonomy element with a nonzero
fixed spinor has to be the identity. -/
theorem boost_fixes (a : ℝ) (ha : a ≠ 0) (s t : ℂ) (hv : (s, t) ≠ 0)
    (h : ((a : ℂ) * s, (↑(a⁻¹) : ℂ) * t) = (s, t)) : a = 1 := by
  obtain ⟨hs, ht⟩ := Prod.mk.inj h
  by_cases hz : s = 0
  · have ht0 : t ≠ 0 := by
      intro htz
      exact hv (by rw [hz, htz]; rfl)
    have hi : (a : ℂ) * t = t := by
      calc
        (a : ℂ) * t = a * (↑(a⁻¹) * t : ℂ) := congrArg ((a : ℂ) * ·) ht.symm
        _ = t := by rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one, one_mul]
    exact Complex.ofReal_eq_one.mp (mul_right_cancel₀ ht0 (hi.trans (one_mul t).symm))
  · exact Complex.ofReal_eq_one.mp (mul_right_cancel₀ hz (hs.trans (one_mul s).symm))

end MO107984

/-!
A compact flat Lorentzian 3-manifold in affine coordinates.
The spacetime point (x,y,z) denotes the symmetric matrix [[x,y],[y,z]].
-/

namespace MO107984.CompactSpin

noncomputable section

abbrev Space := ℝ × ℝ × ℝ

structure Deck where
  a : ℤ
  b : ℤ
  c : ℤ

def act (g : Deck) (p : Space) : Space :=
  (p.1 + 2 * g.c * p.2.1 + (g.c : ℝ)^2 * p.2.2 + g.a,
   p.2.1 + g.c * p.2.2 + g.b, p.2.2 + g.c)

def quad (v : Space) : ℝ := v.2.1 ^ 2 - v.1 * v.2.2

def unitD : Deck := ⟨0,0,0⟩

def compose (g h : Deck) : Deck := ⟨g.a + h.a + 2 * g.c * h.b + g.c^2 * h.c, g.b + h.b + g.c * h.c, g.c + h.c⟩

def inverse (g : Deck) : Deck := ⟨-g.a + 2 * g.c * g.b - g.c^3, -g.b + g.c^2, -g.c⟩

instance : Group Deck where
  one := unitD
  mul := compose
  inv := inverse
  one_mul g := by
    change compose unitD g = g
    cases g; simp [unitD, compose]
  mul_one g := by
    change compose g unitD = g
    cases g; simp [unitD, compose]
  mul_assoc g h k := by
    change compose (compose g h) k = compose g (compose h k)
    simp only [compose, Deck.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  inv_mul_cancel g := by
    change compose (inverse g) g = unitD
    simp only [unitD, compose, inverse, Deck.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

@[simp] theorem c_mul (g h : Deck) : (g * h).c = g.c + h.c := rfl

theorem act_one (p : Space) : act 1 p = p := by
  change act ⟨0,0,0⟩ p = p
  simp [act]

theorem act_mul (g h : Deck) (p : Space) : act (g*h) p = act g (act h p) := by
  change act ⟨g.a + h.a + 2*g.c*h.b + g.c^2*h.c, g.b + h.b + g.c*h.c, g.c+h.c⟩ p = _
  simp only [act, Prod.mk.injEq]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

instance : MulAction Deck Space where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

theorem free (g : Deck) (p : Space) (hf : act g p = p) : g = 1 := by
  rcases g with ⟨a,b,c⟩
  rcases p with ⟨x,y,z⟩
  simp only [act, Prod.mk.injEq] at hf
  have hc : c = 0 := by exact_mod_cast (add_eq_left.mp hf.2.2)
  subst c
  simp at hf
  rcases hf with ⟨rfl,rfl⟩
  rfl

def symmMat (v : Space) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v.1, v.2.1; v.2.1, v.2.2]

def liftMat (g : Deck) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, (g.c : ℝ); 0, 1]

theorem lift_det (g : Deck) : (liftMat g).det = 1 := by
  simp [Matrix.det_fin_two, liftMat]

theorem lift_mul (g h : Deck) : liftMat (g*h) = liftMat g * liftMat h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem quad_det (v : Space) : quad v = -(symmMat v).det := by
  simp [Matrix.det_fin_two, quad, symmMat]
  ring

theorem lift_linear_part (g : Deck) (p q : Space) :
    symmMat (act g p - act g q) =
      liftMat g * symmMat (p-q) * (liftMat g).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmMat, act, liftMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem metric (g : Deck) (p q : Space) :
    quad (act g p - act g q) = quad (p-q) := by
  simp [quad_det, lift_linear_part, Matrix.det_mul, lift_det]

theorem future (g : Deck) (p q : Space) :
    (quad (act g p - act g q) < 0 ∧ 0 < (act g p - act g q).2.2) ↔
    (quad (p-q) < 0 ∧ 0 < (p-q).2.2) := by
  rw [metric]
  simp [act]

theorem smooth_act (g : Deck) : ContDiff ℝ ⊤ (act g) := by
  unfold act
  fun_prop

/-! The z-shift fixes c first, after which the remaining two shifts are independent. -/

def cube : Set Space := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem cube_compact : IsCompact cube :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

def cell : Set Space := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

theorem shift_unique (x : ℝ) : ∃! n : ℤ, x + n ∈ Set.Ico (0 : ℝ) 1 := by
  simp only [← Int.floor_eq_zero_iff, Int.floor_add_intCast]
  exact ⟨-⌊x⌋, add_neg_cancel _, fun n hn => by omega⟩

theorem unique_representative (p : Space) : ∃! g : Deck, act g p ∈ cell := by
  obtain ⟨c, hc, hcz⟩ := shift_unique p.2.2
  obtain ⟨b, hb, hby⟩ := shift_unique (p.2.1 + c * p.2.2)
  obtain ⟨a, ha, hax⟩ := shift_unique (p.1 + 2 * c * p.2.1 + (c : ℝ)^2 * p.2.2)
  refine ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, ?_⟩
  rintro ⟨i, j, k⟩ ⟨hx, hy, hz⟩
  have hk : k = c := hcz _ hz
  subst k
  have hj : j = b := hby _ hy
  have hi : i = a := hax _ hx
  rw [hi, hj]

theorem covers (p : Space) : ∃ g : Deck, act g p ∈ cube := by
  obtain ⟨g, hx, hy, hz⟩ := (unique_representative p).exists
  exact ⟨g, Set.Ico_subset_Icc_self hx, Set.Ico_subset_Icc_self hy, Set.Ico_subset_Icc_self hz⟩

/-- The two endpoints recover all three translation parameters polynomially.
    The integral triples form a closed discrete subset of this parameter space. -/
theorem finite_transport (K : Set Space) (hK : IsCompact K) :
    {g : Deck | ∃ p ∈ K, act g p ∈ K}.Finite := by
  let params : Space × Space → Space := fun (p, q) =>
    let c := q.2.2 - p.2.2
    (q.1 - (p.1 + 2 * c * p.2.1 + c^2 * p.2.2), q.2.1 - (p.2.1 + c * p.2.2), c)
  have hparams : Continuous params := by unfold params; fun_prop
  have hi := Int.isClosedEmbedding_coe_real
  have hfin := ((hi.prodMap (hi.prodMap hi)).isCompact_preimage
    ((hK.prod hK).image hparams)).finite_of_discrete
  refine (hfin.image (fun t => Deck.mk t.1 t.2.1 t.2.2)).subset ?_
  rintro g ⟨p, hp, hgp⟩
  refine ⟨(g.a, g.b, g.c), ?_, rfl⟩
  change _ ∈ params '' (K ×ˢ K)
  exact ⟨(p, act g p), ⟨hp, hgp⟩, by simp [params, act]⟩

instance : ContinuousConstSMul Deck Space :=
  ⟨fun g => (smooth_act g).continuous⟩

instance : IsCancelSMul Deck Space :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr free

instance : ProperlyDiscontinuousSMul Deck Space where
  finite_disjoint_inter_image := by
    intro K L hK hL
    apply (finite_transport (K ∪ L) (hK.union hL)).subset
    rintro g ⟨_, ⟨p, hp, rfl⟩, hgp⟩
    exact ⟨p, Or.inl hp, Or.inr hgp⟩

abbrev Model := Quotient (MulAction.orbitRel Deck Space)

def proj : Space → Model := Quotient.mk _

theorem covering : IsCoveringMap proj :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Deck) (E := Space)).isCoveringMap

theorem compact_quotient : CompactSpace Model := by
  have heq : proj '' cube = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g,hg⟩ := covers p
    exact ⟨act g p, hg, Quotient.sound (show act g p ∈ MulAction.orbit Deck p from ⟨g,rfl⟩)⟩
  exact ⟨heq ▸ cube_compact.image covering.continuous⟩

theorem hausdorff_quotient : T2Space Model := by infer_instance
/-- Complex spin representation of the unipotent lift. -/
noncomputable def spinShear (g : Deck) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (v.1 + g.c * v.2, v.2)
  map_add' v w := by apply Prod.ext <;> simp; ring
  map_smul' a v := by apply Prod.ext <;> simp; ring

/-- Parallel sections in the trivialization over Minkowski space.
The untwisted choice is ε = 1. Sign characters give the other lifts. -/
def parallelFields (ε : Deck → ℂ) : Submodule ℂ (Space → ℂ × ℂ) where
  carrier := {f | (∀ p, HasFDerivAt f (0 : Space →L[ℝ] (ℂ × ℂ)) p) ∧
    ∀ g p, f (act g p) = ε g • spinShear g (f p)}
  zero_mem' := ⟨fun p => hasFDerivAt_const (0 : ℂ × ℂ) p, by simp⟩
  add_mem' := by
    rintro f k ⟨hf, ef⟩ ⟨hk, ek⟩
    exact ⟨fun p => by simpa using (hf p).add (hk p),
      fun g p => by simp [ef g p, ek g p, smul_add]⟩
  smul_mem' := by
    rintro a f ⟨hf, ef⟩
    exact ⟨fun p => by simpa using (hf p).const_smul a,
      fun g p => by simp [ef g p, smul_comm a (ε g)]⟩

theorem parallel_constant {ε : Deck → ℂ} {f : Space → ℂ × ℂ}
    (hf : f ∈ parallelFields ε) (p q : Space) : f p = f q :=
  is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun r => (hf.1 r).differentiableAt)
    (fun r => (hf.1 r).fderiv) p q

theorem parallel_one : Module.finrank ℂ (parallelFields 1) = 1 := by
  let e : Space → ℂ × ℂ := fun _ => (1, 0)
  have he : e ∈ parallelFields 1 := by
    refine ⟨fun p => hasFDerivAt_const (1, 0) p, ?_⟩
    intro g p
    simp [e, spinShear]
  have hspan : parallelFields 1 = Submodule.span ℂ {e} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
    intro f hf
    have heq := hf.2 ⟨0, 0, 1⟩ 0
    rw [parallel_constant hf _ 0] at heq
    have hz : (f 0).2 = 0 := by
      simpa [spinShear] using congrArg Prod.fst heq
    refine Submodule.mem_span_singleton.mpr ⟨(f 0).1, ?_⟩
    funext p
    rw [parallel_constant hf p 0]
    apply Prod.ext <;> simp [e, hz]
  rw [hspan]
  apply finrank_span_singleton
  intro h
  simpa [e] using congrArg Prod.fst (congrFun h 0)

theorem twisted_zero {ε : Deck → ℂ} (h : ∃ g, ε g ≠ 1) : parallelFields ε = ⊥ := by
  obtain ⟨g, hg⟩ := h
  have kill (z : ℂ) (hz : z = ε g * z) : z = 0 := by
    by_contra hne
    exact hg (mul_right_cancel₀ hne (hz.symm.trans (one_mul z).symm))
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  funext p
  have heq := hf.2 g p
  rw [parallel_constant hf _ p] at heq
  have ht : (f p).2 = 0 := kill _ (congrArg Prod.snd heq)
  have hs : (f p).1 = 0 := by
    apply kill
    simpa [spinShear, ht] using congrArg Prod.fst heq
  exact Prod.ext hs ht

theorem lift_on_spinors (g : Deck) (s t : ℂ) :
    ((liftMat g).map Complex.ofReal).mulVec ![s,t] =
      ![(spinShear g (s,t)).1, (spinShear g (s,t)).2] := by
  ext i
  fin_cases i <;> simp [liftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, spinShear]

theorem compact_example :
    CompactSpace Model ∧ T2Space Model ∧ IsCoveringMap proj ∧
    (∀ g : Deck, ∀ p q : Space, quad (act g p - act g q) = quad (p-q)) ∧
    (∀ g : Deck, (liftMat g).det = 1) ∧
    (∀ g h : Deck, liftMat (g*h) = liftMat g * liftMat h) ∧
    Module.finrank ℂ (parallelFields 1) = 1 :=
  ⟨compact_quotient, hausdorff_quotient, covering, metric, lift_det, lift_mul, parallel_one⟩

end
end MO107984.CompactSpin

theorem OMA.solution : type_of% @OMA.S_mo_107984.main := by
  refine ⟨MO107984.rigidity, ?_, ?_⟩
  · intro H hu V
    by_cases hi : ∀ g ∈ H, g = 1
    · right
      have ht : V = ⊤ := by
        apply eq_top_iff.mpr
        intro v _ g hg
        rw [hi g hg, Matrix.one_mulVec]
      rw [ht]
      simp
    · left
      have hb : V = ⊥ := by
        apply eq_bot_iff.mpr
        intro v hv
        change v = 0
        by_contra hn
        apply hi
        intro g hg
        exact MO107984.rigidity g (hu g hg).1 (hu g hg).2 ⟨v, hn, hv g hg⟩
      rw [hb]
      simp
  · intro J
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.mul_apply, Matrix.diagonal_apply]
    · intro W
      let e : Fin 2 → ℝ := ![1,0]
      have he : e ∈ W := by
        change J.mulVec e = e
        ext i
        fin_cases i <;> simp [J, e, Matrix.mulVec_diagonal]
      have hw : W = Submodule.span ℝ {e} := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
        intro v hv
        change J.mulVec v = v at hv
        have h : -v 1 = v 1 := by simpa [J, Matrix.mulVec_diagonal] using congrFun hv 1
        have hz : v 1 = 0 := neg_eq_self.mp h
        refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
        ext i
        fin_cases i <;> simp [e, hz]
      rw [hw]
      apply finrank_span_singleton
      intro h
      simpa [e] using congrFun h 0
