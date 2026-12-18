import CF.P01.LargeParameterIntermediate
import CF.P01.LargeParameterUniform
import CF.P01.LargeParameterTrial

/-!
# P01 A13: the large-real-parameter optimizer angle

The exact mean-value identity and the uniform curvature remainder determine
both the inverse-cubic scale and its natural leading coefficient.
-/

namespace CF.P01.LargeParameter

open Filter Asymptotics Set
open CF.P01.ContinuousBranch

theorem angle_expansion :
    (fun p : ℝ => angle p - alpha p - (Real.pi ^ 3 / 2) * (1 / p) ^ 3)
      =O[atTop] (fun p => (1 / p) ^ 4) := by
  have hm : ∀ᶠ p in atTop, meanPoint p ∈ Icc (alpha p) (Real.pi / p) := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    exact meanPoint_mem_trial_interval hp
  have hk := second_derivative_remainder_isBigO hm
  have hs : ∀ᶠ p in atTop,
      trialSlope p + (p * deriv (equation p) (meanPoint p)) *
        (angle p - alpha p) = 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    exact (meanPoint_spec hp).2
  exact stationary_displacement_expansion trialSlope_expansion hk hs

theorem angle_displacement_isBigO :
    (fun p : ℝ => angle p - alpha p) =O[atTop] (fun p => (1 / p) ^ 3) :=
  leading_isBigO angle_expansion

theorem source_angle_expansion :
    (fun p : ℝ => angle p -
      (Real.pi / (p + 1) + Real.pi ^ 3 / (2 * p ^ 3)))
      =O[atTop] (fun p => (1 / p) ^ 4) := by
  apply angle_expansion.congr_left
  intro p
  unfold alpha
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.source_angle_expansion
