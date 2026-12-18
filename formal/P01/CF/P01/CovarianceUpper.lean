import CF.P01.VarianceIdentity

/-!
# P01 R43: sharp complex covariance inequality for arbitrary dependence

For any measurable complex unit-disk-valued pair on a probability space,
  |E(ZW)-EZ EW|² ≤ (1-|EZ|²)(1-|EW|²).
This is the universal upper-bound core in the paper's dimension two
case. It uses the genuine complex L² Cauchy–Schwarz inequality.
-/

namespace CF.P01

open MeasureTheory

/-- Sharp squared covariance inequality for dependent complex
    variables with values in the closed unit disk. -/
theorem complex_unitDisk_covariance_sq_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ)
    (hZ : Measurable Z) (hW : Measurable W)
    (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) :
    ‖pairDefect μ Z W‖ ^ 2 ≤
      (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) *
      (1 - ‖∫ ω, W ω ∂μ‖ ^ 2) := by
  let m : ℂ := ∫ ω, Z ω ∂μ
  let n : ℂ := ∫ ω, W ω ∂μ
  have hIZ : Integrable Z μ := unitDisk_integrable μ Z hZ hBZ
  have hIW : Integrable W μ := unitDisk_integrable μ W hW hBW
  have hIZW : Integrable (fun ω => Z ω * W ω) μ :=
    unitDisk_integrable_product μ Z W hZ hW hBZ hBW
  have hMeanZ : ‖m‖ ≤ 1 := complex_mean_norm_le_one μ Z hIZ hBZ
  have hMeanW : ‖n‖ ≤ 1 := complex_mean_norm_le_one μ W hIW hBW
  have hCStar : MemLp (fun ω => star (Z ω - m)) 2 μ := by
    have hStrong : AEStronglyMeasurable
        (fun ω => star (Z ω - m)) μ := by fun_prop
    refine MemLp.of_bound hStrong 2 ?_
    filter_upwards [hBZ] with ω hz
    calc
      ‖star (Z ω - m)‖ = ‖Z ω - m‖ := norm_star _
      _ ≤ ‖Z ω‖ + ‖m‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hCW : MemLp (fun ω => W ω - n) 2 μ :=
    centered_memLp_two μ W hW hBW
  have hCS := complex_integral_cs_sq μ
    (fun ω => star (Z ω - m)) (fun ω => W ω - n) hCStar hCW
  have hProdPoint (ω : Ω) :
      (W ω - n) * star (star (Z ω - m)) =
        (Z ω - m) * (W ω - n) := by
    simp only [star_star]
    ring
  have hProdIntegral :
      (∫ ω, (W ω - n) * star (star (Z ω - m)) ∂μ) =
      (∫ ω, (Z ω - m) * (W ω - n) ∂μ) :=
    integral_congr_ae (Filter.Eventually.of_forall hProdPoint)
  rw [hProdIntegral] at hCS
  have hCS' :
      ‖∫ ω, (Z ω - m) * (W ω - n) ∂μ‖ ^ 2 ≤
        (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) *
        (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) := by
    simpa only [norm_star] using hCS
  have hVarZ :
      (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) ≤ 1 - ‖m‖ ^ 2 :=
    unitDisk_centered_variance_le μ Z hZ hBZ
  have hVarW :
      (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) ≤ 1 - ‖n‖ ^ 2 :=
    unitDisk_centered_variance_le μ W hW hBW
  have hNZ : 0 ≤ 1 - ‖m‖ ^ 2 := by
    nlinarith [norm_nonneg m]
  have hWN : 0 ≤
      (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hProd :
      (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) *
        (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) ≤
        (1 - ‖m‖ ^ 2) * (1 - ‖n‖ ^ 2) :=
    mul_le_mul hVarZ hVarW hWN hNZ
  change ‖pairDefect μ Z W‖ ^ 2 ≤
      (1 - ‖m‖ ^ 2) * (1 - ‖n‖ ^ 2)
  rw [pairDefect_eq_centered μ Z W hIZ hIW hIZW]
  exact hCS'.trans hProd

end CF.P01

#print axioms CF.P01.complex_unitDisk_covariance_sq_le
