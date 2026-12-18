import CF.P01.L2SharpCS

/-!
# P01 R42: exact complex variance identity on arbitrary probability spaces

A unit-disc-valued complex random variable satisfies
  E |Z - E Z|² = E |Z|² - |E Z|² ≤ 1 - |E Z|².
This is a purely analytical identity, not a two-atom computation.
-/

namespace CF.P01

open MeasureTheory

/-- The exact complex variance identity, with all integrability
    supplied by the unit-disk assumption. -/
theorem unitDisk_centered_variance_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    (∫ ω, ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2 ∂μ) =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖∫ u, Z u ∂μ‖ ^ 2 := by
  let m : ℂ := ∫ ω, Z ω ∂μ
  have hIntZ : Integrable Z μ := unitDisk_integrable μ Z hZ hBound
  have hL2 : MemLp Z 2 μ := unitDisk_memLp_two μ Z hZ hBound
  have hL2Center :
      MemLp (fun ω => Z ω - m) 2 μ :=
    centered_memLp_two μ Z hZ hBound
  have hIntSq : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    hL2.norm.integrable_sq
  have hIntSqCenter : Integrable (fun ω => ‖Z ω - m‖ ^ 2) μ :=
    hL2Center.norm.integrable_sq
  have hIntCross : Integrable (fun ω => inner ℂ m (Z ω)) μ := by
    simpa only [RCLike.inner_apply] using
      hIntZ.mul_const ((starRingEnd ℂ) m)
  have hCrossReal :
      (∫ ω, (inner ℂ (Z ω) m).re ∂μ) = ‖m‖ ^ 2 := by
    calc
      (∫ ω, (inner ℂ (Z ω) m).re ∂μ) =
          (∫ ω, (inner ℂ m (Z ω)).re ∂μ) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun ω => by
              simpa only [RCLike.re_eq_complex_re] using
                (inner_re_symm (𝕜 := ℂ) (Z ω) m))
      _ = (∫ ω, inner ℂ m (Z ω) ∂μ).re := by
        simpa only [RCLike.re_eq_complex_re] using
          (integral_re hIntCross)
      _ = (inner ℂ m m).re := by rw [integral_inner hIntZ m]
      _ = ‖m‖ ^ 2 := by
        simpa only [RCLike.re_eq_complex_re] using
          (norm_sq_eq_re_inner (𝕜 := ℂ) m).symm
  have hPoint (ω : Ω) :
      ‖Z ω - m‖ ^ 2 =
        ‖Z ω‖ ^ 2 - 2 * (inner ℂ (Z ω) m).re + ‖m‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) (Z ω) m
  have hIntCrossReal : Integrable
      (fun ω => (inner ℂ (Z ω) m).re) μ := by
    have hConj : Integrable (fun ω => inner ℂ (Z ω) m) μ := by
      have hMeas : AEStronglyMeasurable
          (fun ω => inner ℂ (Z ω) m) μ := by fun_prop
      refine Integrable.of_bound hMeas (‖m‖) ?_
      filter_upwards [hBound] with ω hw
      calc
        ‖inner ℂ (Z ω) m‖ ≤ ‖Z ω‖ * ‖m‖ :=
          norm_inner_le_norm _ _
        _ ≤ 1 * ‖m‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = ‖m‖ := one_mul _
    exact hConj.re
  have hDiff : Integrable
      (fun ω => ‖Z ω‖ ^ 2 -
        2 * (inner ℂ (Z ω) m).re) μ :=
    hIntSq.sub (hIntCrossReal.const_mul 2)
  have hIntegral :
      (∫ ω, ‖Z ω‖ ^ 2 -
        2 * (inner ℂ (Z ω) m).re + ‖m‖ ^ 2 ∂μ) =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) -
        2 * (∫ ω, (inner ℂ (Z ω) m).re ∂μ) + ‖m‖ ^ 2 := by
    have hAdd := integral_add hDiff (integrable_const (‖m‖ ^ 2))
    have hSub := integral_sub hIntSq (hIntCrossReal.const_mul 2)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const] at hAdd hSub
    rw [hAdd, hSub, integral_const_mul]
    have hMass : μ.real Set.univ = 1 := by simp
    rw [hMass]
    simp
  change (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2
  calc
    (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) =
        (∫ ω, ‖Z ω‖ ^ 2 -
          2 * (inner ℂ (Z ω) m).re + ‖m‖ ^ 2 ∂μ) := by
            exact integral_congr_ae (Filter.Eventually.of_forall hPoint)
    _ = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) -
      2 * (∫ ω, (inner ℂ (Z ω) m).re ∂μ) + ‖m‖ ^ 2 := hIntegral
    _ = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
      rw [hCrossReal]
      ring

/-- The centered complex second moment is at most 1-|E Z|². -/
theorem unitDisk_centered_variance_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    (∫ ω, ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2 ∂μ) ≤
      1 - ‖∫ u, Z u ∂μ‖ ^ 2 := by
  have hMem : MemLp Z 2 μ := unitDisk_memLp_two μ Z hZ hBound
  have hSqInt : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    hMem.norm.integrable_sq
  have hSqBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 ≤ 1 := by
    filter_upwards [hBound] with ω hw
    nlinarith [mul_nonneg (norm_nonneg (Z ω)) (sub_nonneg.mpr hw)]
  have hSqIntegral :
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ (1 : ℝ) := by
    calc
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤
          (∫ _ω, (1 : ℝ) ∂μ) :=
            integral_mono_ae hSqInt (integrable_const 1) hSqBound
      _ = 1 := by simp
  rw [unitDisk_centered_variance_identity μ Z hZ hBound]
  linarith

end CF.P01

#print axioms CF.P01.unitDisk_centered_variance_identity
#print axioms CF.P01.unitDisk_centered_variance_le
