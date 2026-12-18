import CF.P01.CovarianceUpper
import CF.P01.PrescribedTwoWitness

/-!
# P01 R44: the full universal two-coordinate upper bound

Combining the exact covariance L² inequality, the variance identity,
and the source's prescribed complex mean moduli gives the sharp d=2
upper bound. R40 independently supplies an attaining probability
coupling with a common fair sign, including r=0 and r=1.
-/

namespace CF.P01

open MeasureTheory

/-- Two-coordinate P01 defect is exactly ordinary complex covariance. -/
theorem factorizationDefect_two_eq_pairDefect
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Fin 2 → Ω → ℂ) :
    factorizationDefect μ Z = pairDefect μ (Z 0) (Z 1) := by
  simp [factorizationDefect, pairDefect, Fin.prod_univ_two]

/-- Sharp upper bound with the actual complex mean moduli. -/
theorem two_coordinate_universal_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin 2 → Ω → ℂ)
    (hZ0 : Measurable (Z 0)) (hZ1 : Measurable (Z 1))
    (hB0 : ∀ᵐ ω ∂μ, ‖Z 0 ω‖ ≤ 1)
    (hB1 : ∀ᵐ ω ∂μ, ‖Z 1 ω‖ ≤ 1) :
    ‖factorizationDefect μ Z‖ ≤
      Real.sqrt (1 - ‖∫ ω, Z 0 ω ∂μ‖ ^ 2) *
      Real.sqrt (1 - ‖∫ ω, Z 1 ω ∂μ‖ ^ 2) := by
  have hI0 := unitDisk_integrable μ (Z 0) hZ0 hB0
  have hI1 := unitDisk_integrable μ (Z 1) hZ1 hB1
  have hM0 := complex_mean_norm_le_one μ (Z 0) hI0 hB0
  have hM1 := complex_mean_norm_le_one μ (Z 1) hI1 hB1
  have hN0 : 0 ≤ 1 - ‖∫ ω, Z 0 ω ∂μ‖ ^ 2 := by
    nlinarith [norm_nonneg (∫ ω, Z 0 ω ∂μ)]
  have hN1 : 0 ≤ 1 - ‖∫ ω, Z 1 ω ∂μ‖ ^ 2 := by
    nlinarith [norm_nonneg (∫ ω, Z 1 ω ∂μ)]
  have hSq := complex_unitDisk_covariance_sq_le
    μ (Z 0) (Z 1) hZ0 hZ1 hB0 hB1
  have hRoot : ‖pairDefect μ (Z 0) (Z 1)‖ ≤
      Real.sqrt
        ((1 - ‖∫ ω, Z 0 ω ∂μ‖ ^ 2) *
         (1 - ‖∫ ω, Z 1 ω ∂μ‖ ^ 2)) := by
    have hprod : 0 ≤ (1 - ‖∫ ω, Z 0 ω ∂μ‖ ^ 2) *
       (1 - ‖∫ ω, Z 1 ω ∂μ‖ ^ 2) :=
      mul_nonneg hN0 hN1
    have hrootnon := Real.sqrt_nonneg
       ((1 - ‖∫ ω, Z 0 ω ∂μ‖ ^ 2) *
        (1 - ‖∫ ω, Z 1 ω ∂μ‖ ^ 2))
    have hrootpow := Real.sq_sqrt hprod
    nlinarith [norm_nonneg (pairDefect μ (Z 0) (Z 1))]
  rw [factorizationDefect_two_eq_pairDefect]
  simpa only [Real.sqrt_mul hN0] using hRoot

/-- The universal upper bound stated with independently specified
    mean moduli r,s. Arbitrary coupling, no independence hypothesis. -/
theorem two_prescribed_profile_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin 2 → Ω → ℂ) (r s : ℝ)
    (hZ0 : Measurable (Z 0)) (hZ1 : Measurable (Z 1))
    (hB0 : ∀ᵐ ω ∂μ, ‖Z 0 ω‖ ≤ 1)
    (hB1 : ∀ᵐ ω ∂μ, ‖Z 1 ω‖ ≤ 1)
    (hr : ‖∫ ω, Z 0 ω ∂μ‖ = r)
    (hs : ‖∫ ω, Z 1 ω ∂μ‖ = s) :
    ‖factorizationDefect μ Z‖ ≤
      Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - s ^ 2) := by
  have h := two_coordinate_universal_upper μ Z
    hZ0 hZ1 hB0 hB1
  simpa only [hr, hs] using h

end CF.P01

#print axioms CF.P01.factorizationDefect_two_eq_pairDefect
#print axioms CF.P01.two_coordinate_universal_upper
#print axioms CF.P01.two_prescribed_profile_upper
