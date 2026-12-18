import CF.P01.UnsaturatedAttainment
import CF.P01.PhaseAlignment

/-!
# P01 R54 — sharp unsaturated upper bound for arbitrary complex means

The R51 finite induction was proved after normalizing every
complex marginal mean to its real nonnegative modulus. This module
removes that normalization assumption. Each coordinate is rotated by
alignPhase(E Z_i); its mean becomes its original modulus, while
the norm of the full factorization defect is preserved by R31.

The resulting upper bound is the source P01 thm:profile upper
bound for every finite dimension with total arccos angle <= pi.
-/

namespace CF.P01

open MeasureTheory

/-- Source P01 non-saturated upper bound, all finite dimensions,
    arbitrary probability spaces and arbitrary dependence, without
    assuming real or nonzero complex coordinate means. -/
theorem profile_unsaturated_general_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i : Fin d, Measurable (Z i))
    (hB : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hTotal :
      (∑ i : Fin d, Real.arccos ‖∫ ω, Z i ω ∂μ‖) ≤ Real.pi) :
    ‖factorizationDefect μ Z‖ ≤
      (∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖) -
        Real.cos (∑ i : Fin d,
          Real.arccos ‖∫ ω, Z i ω ∂μ‖) := by
  let m : Fin d → ℂ := fun i => ∫ ω, Z i ω ∂μ
  let θ : Fin d → ℝ := fun i => Real.arccos ‖m i‖
  let a : Fin d → ℂ := fun i => alignPhase (m i)
  let W : Fin d → Ω → ℂ := fun i ω => a i * Z i ω
  have hInt (i : Fin d) : Integrable (Z i) μ :=
    unitDisk_integrable μ (Z i) (hMeas i) (hB i)
  have hMeanBound (i : Fin d) : ‖m i‖ ≤ 1 :=
    complex_mean_norm_le_one μ (Z i) (hInt i) (hB i)
  have hCos (i : Fin d) : Real.cos (θ i) = ‖m i‖ := by
    dsimp [θ]
    exact Real.cos_arccos (by linarith [norm_nonneg (m i)])
      (hMeanBound i)
  have hAngle : ∀ i : Fin d,
      0 ≤ θ i ∧ 0 ≤ Real.cos (θ i) := by
    intro i
    refine ⟨Real.arccos_nonneg _, ?_⟩
    rw [hCos i]
    exact norm_nonneg _
  have hWmeas : ∀ i : Fin d, Measurable (W i) := by
    intro i
    change Measurable (fun ω => alignPhase (m i) * Z i ω)
    exact measurable_const.mul (hMeas i)
  have hWbound : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ 1 := by
    intro i
    filter_upwards [hB i] with ω hi
    change ‖alignPhase (m i) * Z i ω‖ ≤ 1
    simpa only [norm_mul, alignPhase_norm, one_mul] using hi
  have hWmean : ∀ i : Fin d,
      (∫ ω, W i ω ∂μ) = (Real.cos (θ i) : ℂ) := by
    intro i
    change (∫ ω, alignPhase (m i) * Z i ω ∂μ) =
      (Real.cos (θ i) : ℂ)
    rw [alignPhase_integral]
    exact congrArg (fun x : ℝ => (x : ℂ)) (hCos i).symm
  have hTotal' : (∑ i : Fin d, θ i) ≤ Real.pi := by
    simpa only [θ, m] using hTotal
  have hUpper := finite_profile_unsaturated_upper μ
    Finset.univ W θ
    (fun i _ => hWmeas i)
    (fun i _ => hWbound i)
    (fun i _ => hAngle i)
    (fun i _ => hWmean i)
    hTotal'
  have hCast :
      (∏ i : Fin d, (Real.cos (θ i) : ℂ)) =
        ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by
    norm_cast
  have hDef :
      factorizationDefect μ W =
        (∫ ω, ∏ i : Fin d, W i ω ∂μ) -
          ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by
    unfold factorizationDefect
    simp_rw [hWmean]
    rw [hCast]
  have hUpperW : ‖factorizationDefect μ W‖ ≤
      (∏ i : Fin d, Real.cos (θ i)) -
        Real.cos (∑ i : Fin d, θ i) := by
    rw [hDef]
    simpa only using hUpper
  have hInv : ‖factorizationDefect μ W‖ =
      ‖factorizationDefect μ Z‖ := by
    exact factorizationDefect_rotate_norm μ a Z
      (fun i => alignPhase_norm (m i))
  have hProduct :
      (∏ i : Fin d, Real.cos (θ i)) =
        ∏ i : Fin d, ‖m i‖ := by
    apply Finset.prod_congr rfl
    intro i hi
    exact hCos i
  calc
    ‖factorizationDefect μ Z‖ =
        ‖factorizationDefect μ W‖ := hInv.symm
    _ ≤ (∏ i : Fin d, Real.cos (θ i)) -
        Real.cos (∑ i : Fin d, θ i) := hUpperW
    _ = (∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖) -
        Real.cos (∑ i : Fin d,
          Real.arccos ‖∫ ω, Z i ω ∂μ‖) := by
      rw [hProduct]

end CF.P01

#print axioms CF.P01.profile_unsaturated_general_upper
