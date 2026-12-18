import CF.P01.LargeParameterDefs
import Mathlib.Analysis.Calculus.Taylor

/-!
# P01 A13: exact intermediate-point identities

The mean-value and Taylor points stay in the original optimizer interval.
Their later use requires no regularity of these choices in the parameter.
-/

namespace CF.P01.LargeParameter

open Set Filter
open scoped Topology
open CF.P01.ContinuousBranch

theorem cos_pos_between_trial_and_angle {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc (alpha p) (angle p)) : 0 < Real.cos t :=
  cos_pos_on_domain hp ⟨le_trans (alpha_pos hp).le ht.1,
    le_trans ht.2 (angle_spec hp).1.2.le⟩

theorem hasDerivAt_value_deriv (p t : ℝ) (hc : 0 < Real.cos t) :
    HasDerivAt (deriv (value p)) (p * deriv (equation p) t) t := by
  have hnear : ∀ᶠ u in 𝓝 t, 0 < Real.cos u :=
    Real.continuous_cos.continuousAt.eventually (Ioi_mem_nhds hc)
  have hev : deriv (value p) =ᶠ[𝓝 t] (fun u => p * equation p u) := by
    filter_upwards [hnear] with u hu
    exact (hasDerivAt_value p u hu).deriv
  exact (((hasDerivAt_equation p t hc).differentiableAt.hasDerivAt).const_mul p).congr_of_eventuallyEq hev

theorem exists_mean_point {p : ℝ} (hp : 2 < p) :
    ∃ t ∈ Ioo (alpha p) (angle p),
      trialSlope p + (p * deriv (equation p) t) * (angle p - alpha p) = 0 := by
  have hab := alpha_lt_angle hp
  have hf : ∀ t ∈ Icc (alpha p) (angle p),
      HasDerivAt (fun u => p * equation p u) (p * deriv (equation p) t) t := by
    intro t ht
    exact ((hasDerivAt_equation p t (cos_pos_between_trial_and_angle hp ht)).differentiableAt.hasDerivAt).const_mul p
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun u => p * equation p u) (fun u => p * deriv (equation p) u) hab
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨t, ht, ?_⟩
  rw [(angle_spec hp).2, mul_zero] at he
  have hm := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  unfold trialSlope
  linarith

noncomputable def meanPoint (p : ℝ) : ℝ :=
  if hp : 2 < p then Classical.choose (exists_mean_point hp) else alpha p

theorem meanPoint_spec {p : ℝ} (hp : 2 < p) :
    meanPoint p ∈ Ioo (alpha p) (angle p) ∧
      trialSlope p + (p * deriv (equation p) (meanPoint p)) *
        (angle p - alpha p) = 0 := by
  rw [meanPoint, dif_pos hp]
  exact Classical.choose_spec (exists_mean_point hp)

theorem meanPoint_mem_trial_interval {p : ℝ} (hp : 2 < p) :
    meanPoint p ∈ Icc (alpha p) (Real.pi / p) :=
  ⟨(meanPoint_spec hp).1.1.le,
    le_trans (meanPoint_spec hp).1.2.le (angle_spec hp).1.2.le⟩

theorem contDiffAt_value_angular (p t : ℝ) (hc : 0 < Real.cos t) :
    ContDiffAt ℝ 2 (value p) t := by
  unfold value
  exact (contDiffAt_id.cos.rpow contDiffAt_const hc.ne').sub
    ((contDiffAt_const.mul contDiffAt_id).cos)

theorem exists_taylor_point {p : ℝ} (hp : 2 < p) :
    ∃ t ∈ Ioo (alpha p) (angle p),
      constant p - trialValue p =
        trialSlope p * (angle p - alpha p) +
          (p * deriv (equation p) t) * (angle p - alpha p) ^ 2 / 2 := by
  have hab := alpha_lt_angle hp
  have hf : ContDiffOn ℝ 2 (value p) (uIcc (alpha p) (angle p)) := by
    rw [uIcc_of_le hab.le]
    intro t ht
    exact (contDiffAt_value_angular p t (cos_pos_between_trial_and_angle hp ht)).contDiffWithinAt
  obtain ⟨t, ht, he⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab.ne hf
  rw [uIoo_of_lt hab] at ht
  have hd : derivWithin (value p) (Icc (alpha p) (angle p)) (alpha p) =
      trialSlope p := by
    exact (hasDerivAt_value p (alpha p) (cos_alpha_pos hp)).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hab) _ ⟨le_rfl, hab.le⟩)
  have hpoly : taylorWithinEval (value p) 1 (uIcc (alpha p) (angle p))
      (alpha p) (angle p) = trialValue p + trialSlope p * (angle p - alpha p) := by
    rw [uIcc_of_le hab.le]
    rw [taylorWithinEval_succ (value p) 0]
    simp only [taylor_within_zero_eval, Nat.cast_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, one_mul, inv_one, pow_one, iteratedDerivWithin_one,
      smul_eq_mul, hd, value_alpha hp]
    ring
  have hsecond : iteratedDeriv 2 (value p) t = p * deriv (equation p) t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_value_deriv p t
      (cos_pos_between_trial_and_angle hp ⟨ht.1.le, ht.2.le⟩)).deriv
  rw [hpoly] at he
  norm_num only [Nat.factorial, Nat.cast_ofNat] at he
  rw [hsecond] at he
  refine ⟨t, ht, ?_⟩
  change value p (angle p) - trialValue p = _
  linarith

noncomputable def taylorPoint (p : ℝ) : ℝ :=
  if hp : 2 < p then Classical.choose (exists_taylor_point hp) else alpha p

theorem taylorPoint_spec {p : ℝ} (hp : 2 < p) :
    taylorPoint p ∈ Ioo (alpha p) (angle p) ∧
      constant p - trialValue p =
        trialSlope p * (angle p - alpha p) +
          (p * deriv (equation p) (taylorPoint p)) * (angle p - alpha p) ^ 2 / 2 := by
  rw [taylorPoint, dif_pos hp]
  exact Classical.choose_spec (exists_taylor_point hp)

theorem taylorPoint_mem_trial_interval {p : ℝ} (hp : 2 < p) :
    taylorPoint p ∈ Icc (alpha p) (Real.pi / p) :=
  ⟨(taylorPoint_spec hp).1.1.le,
    le_trans (taylorPoint_spec hp).1.2.le (angle_spec hp).1.2.le⟩

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.exists_mean_point
#print axioms CF.P01.LargeParameter.exists_taylor_point
