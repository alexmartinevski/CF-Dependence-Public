import CF.P01.LargeParameterAngle

/-!
# P01 A13: the large-real-parameter sharp value

Taylor's second-derivative identity retains the exact coefficient pi^6/8.
The leading trial-value expansion then gives the source first-order formula.
-/

namespace CF.P01.LargeParameter

open Filter Asymptotics Set
open CF.P01.ContinuousBranch

theorem value_gain_expansion :
    (fun p : ℝ => constant p - trialValue p - (Real.pi ^ 6 / 8) * (1 / p) ^ 4)
      =O[atTop] (fun p => (1 / p) ^ 5) := by
  have ht : ∀ᶠ p in atTop, taylorPoint p ∈ Icc (alpha p) (Real.pi / p) := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    exact taylorPoint_mem_trial_interval hp
  have hk := second_derivative_remainder_isBigO ht
  have he : ∀ᶠ p in atTop,
      constant p - trialValue p = trialSlope p * (angle p - alpha p) +
        (p * deriv (equation p) (taylorPoint p)) * (angle p - alpha p) ^ 2 / 2 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    exact (taylorPoint_spec hp).2
  exact (taylor_gain_expansion trialSlope_expansion angle_expansion hk he).congr_left
    (fun p => by ring)

theorem value_gain_isBigO :
    (fun p : ℝ => constant p - trialValue p) =O[atTop] (fun p => (1 / p) ^ 4) :=
  leading_isBigO value_gain_expansion

theorem constant_leading_expansion :
    (fun p : ℝ => constant p - (2 - (Real.pi ^ 2 / 2) * (1 / p)))
      =O[atTop] (fun p => (1 / p) ^ 2) := by
  have hg := value_gain_isBigO.trans (inv_pow_isBigO_of_le (by omega : 2 ≤ 4))
  exact (hg.add trialValue_expansion).congr_left (fun p => by ring)

theorem source_value_gain_expansion :
    (fun p : ℝ => constant p -
      (Real.cos (Real.pi / (p + 1)) +
        Real.rpow (Real.cos (Real.pi / (p + 1))) p + Real.pi ^ 6 / (8 * p ^ 4)))
      =O[atTop] (fun p => (1 / p) ^ 5) := by
  apply value_gain_expansion.congr_left
  intro p
  unfold trialValue alpha
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

theorem source_constant_expansion :
    (fun p : ℝ => constant p - (2 - Real.pi ^ 2 / (2 * p)))
      =O[atTop] (fun p => (1 / p) ^ 2) := by
  apply constant_leading_expansion.congr_left
  intro p
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.source_value_gain_expansion
#print axioms CF.P01.LargeParameter.source_constant_expansion
