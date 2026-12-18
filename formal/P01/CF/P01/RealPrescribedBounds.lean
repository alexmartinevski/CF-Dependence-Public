import CF.P01.RealIntervalProbability

/-!
# P01 A21: exact fixed-marginal parity-anchor inequalities

A fixed sign vector gives a sharp affine supporting inequality for the
joint product expectation.  The entire argument holds on the full
real unit cube, with no rounding to random signs and with no
independence or nonzero-mean assumption.

Taking the minimum over sign vectors of even and odd parity is the
analytic upper-bound half of the publication's prescribed-real-means
interval.  Attainment for prescribed means remains a separate task.
-/

open MeasureTheory

namespace CF.P01.RealInterval

/-- The deterministic anchor inequality, on the full cube. -/
theorem signed_anchor_pointwise
    {d : ℕ} (a x : Fin d → ℝ)
    (ha : ∀ i, |a i| = 1)
    (hx : ∀ i, |x i| ≤ 1) :
    1 - (∏ i : Fin d, a i) * (∏ i : Fin d, x i) ≤
      ∑ i : Fin d, (1 - a i * x i) := by
  have hy : ∀ i : Fin d, |a i * x i| ≤ 1 := by
    intro i
    rw [abs_mul, ha i, one_mul]
    exact hx i
  have h := one_sub_prod_le_sum Finset.univ
    (fun i : Fin d => a i * x i) (fun i _ => hy i)
  simpa only [Finset.prod_mul_distrib] using h

/-- Integrating the full-cube anchor inequality yields an exact
affine constraint on the joint moment and the prescribed means. -/
theorem signed_anchor_expectation
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1)
    (a : Fin d → ℝ) (ha : ∀ i, |a i| = 1) :
    1 - (∏ i : Fin d, a i) *
        (∫ ω, ∏ i : Fin d, X i ω ∂μ) ≤
      ∑ i : Fin d, (1 - a i * (∫ ω, X i ω ∂μ)) := by
  let Y : Fin d → Ω → ℝ := fun i ω => a i * X i ω
  have hYm : ∀ i, Measurable (Y i) :=
    fun i => measurable_const.mul (hX i)
  have hYB : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ 1 := by
    intro i
    filter_upwards [hB i] with ω hω
    change |a i * X i ω| ≤ 1
    rw [abs_mul, ha i, one_mul]
    exact hω
  have hsum := sum_mean_le_dimension_sub_one_add_joint μ Y hYm hYB
  have hmean (i : Fin d) :
      (∫ ω, Y i ω ∂μ) = a i * (∫ ω, X i ω ∂μ) := by
    change (∫ ω, a i * X i ω ∂μ) = _
    rw [integral_const_mul]
  have hprod :
      (∫ ω, ∏ i : Fin d, Y i ω ∂μ) =
        (∏ i : Fin d, a i) * (∫ ω, ∏ i : Fin d, X i ω ∂μ) := by
    change (∫ ω, ∏ i : Fin d, a i * X i ω ∂μ) = _
    simp_rw [Finset.prod_mul_distrib]
    rw [integral_const_mul]
  simp_rw [hmean] at hsum
  rw [hprod] at hsum
  have heq :
      (∑ i : Fin d, (1 - a i * (∫ ω, X i ω ∂μ))) =
        (d : ℝ) - ∑ i : Fin d, (a i * (∫ ω, X i ω ∂μ)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  rw [heq]
  linarith

/-- An even sign anchor gives the lower prescribed-mean endpoint
inequality, without a sign-valuedness assumption on the variables. -/
theorem prescribed_joint_lower_of_even_anchor
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1)
    (a : Fin d → ℝ)
    (ha : ∀ i, |a i| = 1)
    (heven : (∏ i : Fin d, a i) = 1) :
    1 - ∑ i : Fin d, (1 - a i * (∫ ω, X i ω ∂μ)) ≤
      (∫ ω, ∏ i : Fin d, X i ω ∂μ) := by
  have h := signed_anchor_expectation μ X hX hB a ha
  rw [heven] at h
  linarith

/-- An odd sign anchor gives the upper prescribed-mean endpoint
inequality, with the correct orientation of the product sign. -/
theorem prescribed_joint_upper_of_odd_anchor
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1)
    (a : Fin d → ℝ)
    (ha : ∀ i, |a i| = 1)
    (hodd : (∏ i : Fin d, a i) = -1) :
    (∫ ω, ∏ i : Fin d, X i ω ∂μ) ≤
      (∑ i : Fin d, (1 - a i * (∫ ω, X i ω ∂μ))) - 1 := by
  have h := signed_anchor_expectation μ X hX hB a ha
  rw [hodd] at h
  linarith

end CF.P01.RealInterval

#print axioms CF.P01.RealInterval.signed_anchor_expectation
#print axioms CF.P01.RealInterval.prescribed_joint_lower_of_even_anchor
#print axioms CF.P01.RealInterval.prescribed_joint_upper_of_odd_anchor
