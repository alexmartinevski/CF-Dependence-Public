import CF.P01.ScalarAsymptotic

/-!
# FORM P01 R96 — truly universal complex dependence bound

No prescribed marginal norms are assumed. Their admissibility follows
from measurable unit-disk coordinates on an arbitrary probability space.
The same universal scalar maximum is attained by the common fair-sign
coupling, and its gap from two has an explicit dimension-dependent rate.
-/

namespace CF.P01

open MeasureTheory

/-- General P01 upper bound, without fixing marginal norms, together
    with an attaining probability coupling and quantitative sharp rate. -/
theorem universal_complex_defect_no_prescribed_means
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      ‖factorizationDefect μ Z‖ ≤ scalarAngleValue d α ∧
      0 ≤ 2 - scalarAngleValue d α ∧
      2 - scalarAngleValue d α ≤ Real.pi ^ 2 / (2 * (d : ℝ)) ∧
      (∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
        ‖factorizationDefect fairCoin W‖ = scalarAngleValue d α) := by
  obtain ⟨α, hα0, hαπ, hMax, hGapNonneg, hGapRate⟩ :=
    scalar_max_quantitative_rate hd
  have hProf : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
        prescribedMeanProfile r ≤ scalarAngleValue d α := by
    intro r hr
    obtain ⟨β, hβ0, hβπ, hBound⟩ :=
      prescribed_profile_dominated_by_scalar hd r hr
    change prescribedMeanProfile r ≤ scalarAngleValue d β at hBound
    exact hBound.trans (hMax β hβ0 hβπ)
  let r : Fin d → ℝ := fun i => ‖∫ ω, Z i ω ∂μ‖
  have hInt : ∀ i, Integrable (Z i) μ := by
    intro i
    exact unitDisk_integrable μ (Z i) (hMeas i) (hUnit i)
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    exact ⟨norm_nonneg _, complex_mean_norm_le_one μ (Z i) (hInt i) (hUnit i)⟩
  have hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i := by
    intro i
    rfl
  have hUpper :=
    arbitrary_coupling_le_scalar_max hd α hProf μ Z r hr hMeas hUnit hMean
  obtain ⟨W, hWUnit, hWMean, hWDefect⟩ :=
    scalar_equal_angle_attained hd α hα0 hαπ
  exact ⟨α, hα0, hαπ, hUpper, hGapNonneg, hGapRate,
    ⟨W, hWUnit, hWMean, hWDefect⟩⟩

end CF.P01

#print axioms CF.P01.universal_complex_defect_no_prescribed_means
