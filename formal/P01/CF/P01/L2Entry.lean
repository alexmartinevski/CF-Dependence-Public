import CF.P01.CauchySchwarzBoundary
import Mathlib.MeasureTheory.Function.L2Space

/-!
# P01 R38: bounded complex random variables in L²

Transport measurable unit-disk variables, and their centered versions,
into complex L². This removes the integrability side-condition from
the centered covariance theorem in the source setup.
The exact variance identity and L² inner-product identification remain
explicit separate obligations.
-/

namespace CF.P01

open MeasureTheory

/-- A measurable unit-disk variable is square-integrable. -/
theorem unitDisk_memLp_two
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    MemLp Z 2 μ :=
  MemLp.of_bound hZ.aestronglyMeasurable 1 hBound

/-- Its ordinary complex expectation exists without an additional integrability hypothesis. -/
theorem unitDisk_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    Integrable Z μ :=
  Integrable.of_bound hZ.aestronglyMeasurable 1 hBound

/-- The centered variable is also in complex L². -/
theorem centered_memLp_two
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    MemLp (fun ω => Z ω - ∫ u, Z u ∂μ) 2 μ := by
  have hInt := unitDisk_integrable μ Z hZ hBound
  have hMean : ‖∫ u, Z u ∂μ‖ ≤ 1 :=
    complex_mean_norm_le_one μ Z hInt hBound
  have hStrong : AEStronglyMeasurable
      (fun ω => Z ω - ∫ u, Z u ∂μ) μ := by fun_prop
  refine MemLp.of_bound hStrong 2 ?_
  filter_upwards [hBound] with ω hω
  calc
    ‖Z ω - ∫ u, Z u ∂μ‖ ≤ ‖Z ω‖ + ‖∫ u, Z u ∂μ‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hω hMean
    _ = 2 := by norm_num

/-- The pointwise product of two unit-disk variables is integrable. -/
theorem unitDisk_integrable_product
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ) (hZ : Measurable Z) (hW : Measurable W)
    (hBoundZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (hBoundW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) :
    Integrable (fun ω => Z ω * W ω) μ := by
  have hStrong : AEStronglyMeasurable
      (fun ω => Z ω * W ω) μ := by fun_prop
  refine Integrable.of_bound hStrong 1 ?_
  filter_upwards [hBoundZ, hBoundW] with ω hz hw
  rw [norm_mul]
  calc
    ‖Z ω‖ * ‖W ω‖ ≤ 1 * 1 :=
      mul_le_mul hz hw (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

end CF.P01

#print axioms CF.P01.unitDisk_memLp_two
#print axioms CF.P01.unitDisk_integrable
#print axioms CF.P01.centered_memLp_two
#print axioms CF.P01.unitDisk_integrable_product
