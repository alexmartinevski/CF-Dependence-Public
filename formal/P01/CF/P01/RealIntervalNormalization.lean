import CF.P01.RealIntervalDefs
import CF.P01.FiniteProductBound

/-!
# P01 A16: exact real normalization and bounded probability integrals

The real defect is linked to the accepted complex defect without assumptions.
Deterministic signs normalize all means, including zero means. General finite
products remain in the real unit interval almost everywhere.
-/

open MeasureTheory

namespace CF.P01.RealInterval

theorem factorizationDefect_ofReal
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) :
    CF.P01.factorizationDefect μ (fun j ω => (X j ω : ℂ)) =
      (signedDefect μ X : ℂ) := by
  simp only [CF.P01.factorizationDefect, signedDefect,
    ← Complex.ofReal_prod, integral_complex_ofReal, Complex.ofReal_sub]

theorem defect_eq_complex_norm
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) :
    defect μ X = ‖CF.P01.factorizationDefect μ (fun j ω => (X j ω : ℂ))‖ := by
  rw [factorizationDefect_ofReal]
  simp only [defect, Complex.norm_real, Real.norm_eq_abs]

theorem signedDefect_mul
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (a : Fin d → ℝ) (X : Fin d → Ω → ℝ) :
    signedDefect μ (fun j ω => a j * X j ω) =
      (∏ j : Fin d, a j) * signedDefect μ X := by
  have hJoint :
      (∫ ω, (∏ j : Fin d, a j * X j ω) ∂μ) =
        (∏ j : Fin d, a j) * (∫ ω, ∏ j : Fin d, X j ω ∂μ) := by
    simp_rw [Finset.prod_mul_distrib]
    rw [integral_const_mul]
  have hMarginal :
      (∏ j : Fin d, (∫ ω, a j * X j ω ∂μ)) =
        (∏ j : Fin d, a j) * (∏ j : Fin d, (∫ ω, X j ω ∂μ)) := by
    simp_rw [integral_const_mul]
    rw [Finset.prod_mul_distrib]
  unfold signedDefect
  rw [hJoint, hMarginal]
  ring

theorem defect_mul_of_abs_one
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (a : Fin d → ℝ) (X : Fin d → Ω → ℝ)
    (ha : ∀ j, |a j| = 1) :
    defect μ (fun j ω => a j * X j ω) = defect μ X := by
  rw [defect, signedDefect_mul, abs_mul]
  have hp : |∏ j : Fin d, a j| = 1 := by
    rw [Finset.abs_prod]
    simp [ha]
  rw [hp, one_mul]
  rfl

noncomputable def normalizingSign (m : ℝ) : ℝ :=
  if m < 0 then -1 else 1

theorem abs_normalizingSign (m : ℝ) : |normalizingSign m| = 1 := by
  unfold normalizingSign
  split_ifs <;> norm_num

theorem normalizingSign_mul (m : ℝ) : normalizingSign m * m = |m| := by
  unfold normalizingSign
  split_ifs with h
  · rw [abs_of_neg h]
    ring
  · rw [abs_of_nonneg (le_of_not_gt h), one_mul]

noncomputable def normalized
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) (j : Fin d) (ω : Ω) : ℝ :=
  normalizingSign (∫ w, X j w ∂μ) * X j ω

theorem normalized_measurable
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (j : Fin d) :
    Measurable (normalized μ X j) :=
  measurable_const.mul (hX j)

theorem normalized_abs
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) (j : Fin d) (ω : Ω) :
    |normalized μ X j ω| = |X j ω| := by
  rw [normalized, abs_mul, abs_normalizingSign, one_mul]

theorem normalized_mean
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) (j : Fin d) :
    (∫ ω, normalized μ X j ω ∂μ) = |∫ ω, X j ω ∂μ| := by
  unfold normalized
  rw [integral_const_mul, normalizingSign_mul]

theorem defect_normalized
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) :
    defect μ (normalized μ X) = defect μ X := by
  exact defect_mul_of_abs_one μ
    (fun j => normalizingSign (∫ ω, X j ω ∂μ)) X
    (fun j => abs_normalizingSign _)

theorem unitInterval_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (hB : ∀ᵐ ω ∂μ, |f ω| ≤ 1) :
    Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  simpa only [Real.norm_eq_abs] using hB

theorem mean_abs_le_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hB : ∀ᵐ ω ∂μ, |f ω| ≤ 1) :
    |∫ ω, f ω ∂μ| ≤ 1 := by
  have hN : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using hB
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hN

theorem finite_real_product_bound
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (X : ι → Ω → ℝ)
    (hB : ∀ j ∈ s, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) :
    ∀ᵐ ω ∂μ, |∏ j ∈ s, X j ω| ≤ 1 := by
  have hC : ∀ j ∈ s, ∀ᵐ ω ∂μ, ‖(X j ω : ℂ)‖ ≤ 1 := by
    intro j hj
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hB j hj
  have hp := CF.P01.finite_complex_product_unitDisk μ s
    (fun j ω => (X j ω : ℂ)) hC
  filter_upwards [hp] with ω hω
  simpa only [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs] using hω

theorem finite_real_product_integrable
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι)
    (X : ι → Ω → ℝ) (hX : ∀ j ∈ s, Measurable (X j))
    (hB : ∀ j ∈ s, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) :
    Integrable (fun ω => ∏ j ∈ s, X j ω) μ :=
  unitInterval_integrable μ _ (s.measurable_prod hX)
    (finite_real_product_bound μ s X hB)

#print axioms factorizationDefect_ofReal
#print axioms defect_normalized
#print axioms finite_real_product_integrable

end CF.P01.RealInterval
