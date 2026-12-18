import CF.P01.RealIntervalNormalization
import CF.P01.RealIntervalScalar

/-!
# P01 A16: the universal real unit-interval upper bound

The finite cube inequality is integrated on an arbitrary probability space.
Deterministic signs normalize the means without any division by a mean.
All integrability obligations follow from the almost-everywhere unit bounds.
-/

open MeasureTheory

namespace CF.P01.RealInterval

theorem sum_mean_le_dimension_sub_one_add_joint
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ j, Measurable (X j))
    (hB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) :
    (∑ j : Fin d, ∫ ω, X j ω ∂μ) ≤
      (d : ℝ) - 1 + (∫ ω, ∏ j : Fin d, X j ω ∂μ) := by
  have hi : ∀ j, Integrable (X j) μ :=
    fun j => unitInterval_integrable μ (X j) (hX j) (hB j)
  have hs : Integrable (fun ω => ∑ j : Fin d, X j ω) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hp : Integrable (fun ω => ∏ j : Fin d, X j ω) μ :=
    finite_real_product_integrable μ Finset.univ X
      (fun j _ => hX j) (fun j _ => hB j)
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin d, |X j ω| ≤ 1 :=
    ae_all_iff.mpr hB
  have hpoint : ∀ᵐ ω ∂μ,
      (∑ j : Fin d, X j ω) ≤ (d : ℝ) - 1 + ∏ j : Fin d, X j ω := by
    filter_upwards [hall] with ω hω
    exact sum_le_dimension_sub_one_add_prod (fun j => X j ω) hω
  have hle := integral_mono_ae hs ((integrable_const ((d : ℝ) - 1)).add hp) hpoint
  change (∫ ω, (∑ j : Fin d, X j ω) ∂μ) ≤
    ∫ ω, ((d : ℝ) - 1) + (∏ j : Fin d, X j ω) ∂μ at hle
  rw [integral_finsetSum Finset.univ (fun j _ => hi j),
    integral_add (integrable_const ((d : ℝ) - 1)) hp] at hle
  simpa using hle

theorem defect_le_constant
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ) (hX : ∀ j, Measurable (X j))
    (hB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) :
    defect μ X ≤ constant d := by
  let Y : Fin d → Ω → ℝ := normalized μ X
  have hYm : ∀ j, Measurable (Y j) :=
    fun j => normalized_measurable μ X hX j
  have hYB : ∀ j, ∀ᵐ ω ∂μ, |Y j ω| ≤ 1 := by
    intro j
    filter_upwards [hB j] with ω hω
    simpa only [Y, normalized_abs] using hω
  have hm : ∀ j, 0 ≤ (∫ ω, Y j ω ∂μ) ∧ (∫ ω, Y j ω ∂μ) ≤ 1 := by
    intro j
    have he : (∫ ω, Y j ω ∂μ) = |∫ ω, X j ω ∂μ| :=
      normalized_mean μ X j
    rw [he]
    exact ⟨abs_nonneg _, mean_abs_le_one μ (X j) (hB j)⟩
  have hprod : ∀ᵐ ω ∂μ, |∏ j : Fin d, Y j ω| ≤ 1 :=
    finite_real_product_bound μ Finset.univ Y (fun j _ => hYB j)
  have hA : -1 ≤ (∫ ω, ∏ j : Fin d, Y j ω ∂μ) ∧
      (∫ ω, ∏ j : Fin d, Y j ω ∂μ) ≤ 1 :=
    abs_le.mp (mean_abs_le_one μ _ hprod)
  have hsum := sum_mean_le_dimension_sub_one_add_joint μ Y hYm hYB
  have hbound := normalized_defect_le_constant hd
    (fun j => ∫ ω, Y j ω ∂μ) (∫ ω, ∏ j : Fin d, Y j ω ∂μ)
    hm hA hsum
  calc
    defect μ X = defect μ Y := (defect_normalized μ X).symm
    _ ≤ constant d := hbound

#print axioms sum_mean_le_dimension_sub_one_add_joint
#print axioms defect_le_constant

end CF.P01.RealInterval
