import CF.P01.RealInterval
import CF.P01.ContinuousBranch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# P01 A19: the exact real-versus-complex gap

The comparison of the sharp constants follows from the strict cosine
comparison, positivity and monotonicity of integer powers, and the already
accepted strict endpoint inequality. All coefficients are natural.
-/

namespace CF.P01

open MeasureTheory

/-- For every source dimension d ≥ 3, the cosine at π/d lies strictly above
    the real-unit-cube extremizer's marginal mean. -/
theorem one_sub_two_div_lt_cos_pi_div {d : ℕ} (hd : 3 ≤ d) :
    1 - 2 / (d : ℝ) < Real.cos (Real.pi / (d : ℝ)) := by
  by_cases hthree : d = 3
  · subst d
    norm_num [Real.cos_pi_div_three]
  · have hd4 : 4 ≤ d := by omega
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hpi16 : Real.pi ^ 2 < (16 : ℝ) := by
      have hprod : 0 < (4 - Real.pi) * (4 + Real.pi) :=
        mul_pos (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_pos])
      nlinarith
    have hpi4d : Real.pi ^ 2 < 4 * (d : ℝ) := by nlinarith
    have hfrac : (Real.pi / (d : ℝ)) ^ 2 / 2 < 2 / (d : ℝ) := by
      have heq : (Real.pi / (d : ℝ)) ^ 2 / 2 =
          Real.pi ^ 2 / (2 * (d : ℝ) ^ 2) := by
        field_simp [hdpos.ne']
      rw [heq]
      apply (div_lt_iff₀ (by positivity : 0 < 2 * (d : ℝ) ^ 2)).2
      have hid : (2 / (d : ℝ)) * (2 * (d : ℝ) ^ 2) = 4 * (d : ℝ) := by
        field_simp [hdpos.ne']
        ring
      rw [hid]
      exact hpi4d
    have hcos := (Real.one_sub_sq_div_two_le_cos (x := Real.pi / (d : ℝ)))
    linarith

/-- The sharp real unit-interval constant is strictly smaller than the
    sharp complex Fourier constant in every dimension d ≥ 3. -/
theorem realIntervalConstant_lt_complexConstant {d : ℕ} (hd : 3 ≤ d) :
    RealInterval.constant d < sharpScalarConstant d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdreal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have hbase : 0 ≤ 1 - 2 / (d : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hdpos).2
    linarith
  have hcmp := one_sub_two_div_lt_cos_pi_div hd
  have hpow : (1 - 2 / (d : ℝ)) ^ d <
      Real.cos (Real.pi / (d : ℝ)) ^ d :=
    pow_lt_pow_left₀ hcmp hbase (by omega)
  have hlarge : (2 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 2 < d by omega)
  have hendpoint : 1 + Real.cos (Real.pi / (d : ℝ)) ^ d <
      sharpScalarConstant d := by
    have h := ContinuousBranch.constant_gt_endpoint hlarge
    rw [ContinuousBranch.constant_natCast_of_three hd] at h
    simpa only [Real.rpow_natCast] using h
  change 1 + (1 - 2 / (d : ℝ)) ^ d < sharpScalarConstant d
  linarith

/-- Strong universal source consequence: *every* admissible real-valued
    coupling lies strictly below the sharp complex constant. -/
theorem realIntervalDefect_lt_complexConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d)
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) :
    RealInterval.defect μ X < sharpScalarConstant d :=
  (RealInterval.defect_le_constant μ (by omega) X hX hB).trans_lt
    (realIntervalConstant_lt_complexConstant hd)

end CF.P01

#print axioms CF.P01.realIntervalConstant_lt_complexConstant
#print axioms CF.P01.realIntervalDefect_lt_complexConstant
