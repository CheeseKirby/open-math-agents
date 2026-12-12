import Batch4

/-!
# Specializing Chih-Yao Wu's classification to the seven-body question

The mathematics of rigidity is due to Wu and collaborators.
https://hexagonmath.org/2611.00760v1 (Theorem 1.1)
https://github.com/andersonwu2000/Asterism-formalizations/tree/4b489a4cf5273b2309d0cc32219ba3aa0ac4a10c/projects/acs12

Batch4 re-elaborates the dependency closure of ACS12.LowRigidity on the
Left to Solve toolchain. The plane formulation follows the physical question
and the labelling convention of lefttosolve2/open-math-agents PR 227380.
The previous independent check is recorded in LTS desk note 1886231.
-/
namespace ChencinerSeven
abbrev Point := EuclideanSpace ℝ (Fin 2)

theorem rigidity (m : Fin 7 → ℝ) (q : Fin 7 → Point)
    (hm : ∀ i, 0 < m i)
    (hq : ∀ i, ‖q i‖ = 1)
    (hd : Function.Injective q)
    (hc : (∑ i, m i)⁻¹ • (∑ i, m i • q i) = 0)
    (hf : ∃ lam : ℝ, ∀ i, (∑ j ∈ Finset.univ.erase i,
      (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) = (-lam) • q i) :
    (∀ i j, m i = m j) ∧
      ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin 7), ∀ k : Fin 7,
        q (σ k) 0 = Real.cos (θ + 2 * Real.pi * (k.val : ℝ) / 7) ∧
        q (σ k) 1 = Real.sin (θ + 2 * Real.pi * (k.val : ℝ) / 7) := by
  obtain ⟨lam, hforce⟩ := hf
  have htot : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have hsum : ∑ i, m i • q i = 0 :=
    (smul_eq_zero.mp hc).resolve_left (inv_ne_zero htot.ne')
  let toPlane := Complex.orthonormalBasisOneI.repr
  let z := toPlane.symm
  have hz (i j : Fin 7) : ‖z (q j) - z (q i)‖ = ‖q j - q i‖ := by
    rw [← map_sub, z.norm_map]
  let F : ACS12.Configuration 7 1 :=
    { mass := m
      position := fun i => z (q i)
      center := 0
      radius := 1
      coefficient := lam
      mass_pos := hm
      radius_pos := one_pos
      distinct := fun _ _ h => hd (z.injective h)
      on_circle := fun i => by rw [sub_zero, z.norm_map, hq]
      centered := by simp only [sub_zero, ← map_smul, ← map_sum, hsum, map_zero]
      central := by
        intro i
        have hp : (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) := by norm_num
        simpa only [ACS12.forceTerm, hp, Real.rpow_natCast, hz, sub_zero, map_sum,
          map_smul, map_sub] using congrArg z (hforce i) }
  obtain ⟨⟨a, _, ha⟩, θ, σ, angles⟩ := F.rigidity_low (by decide) one_pos le_rfl
  refine ⟨fun i j => (ha i).trans (ha j).symm, θ, σ, fun k => ?_⟩
  let x : ℝ := θ + 2 * Real.pi * (k.val : ℝ) / 7
  have he : z (q (σ k)) = Complex.exp ((x : ℂ) * Complex.I) := by
    simpa only [F, x, CenteredCircle.AllN.unitRay, Complex.ofReal_one, zero_add,
      one_mul, Nat.cast_ofNat] using angles k
  have hv : q (σ k) = toPlane (Complex.exp ((x : ℂ) * Complex.I)) := by
    rw [← he]
    exact (toPlane.apply_symm_apply _).symm
  rw [hv]
  change (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x ∧
    (Complex.exp ((x : ℂ) * Complex.I)).im = Real.sin x
  exact ⟨Complex.exp_ofReal_mul_I_re x, Complex.exp_ofReal_mul_I_im x⟩

end ChencinerSeven

#print axioms ACS12.Configuration.rigidity_low
#print axioms ChencinerSeven.rigidity
