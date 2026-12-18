import CF.P01.ContinuousBranch

/-!
# P01 A17 — natural coordinates for the rational scalar parameter

The selected angle and constant are the previously verified continuous branch.
Natural numerator and positive denominator need not be relatively prime.
-/

namespace CF.P01.RationalParameter

/-- The real parameter represented by two natural numbers. -/
noncomputable def parameter (r s : ℕ) : ℝ := (r : ℝ) / (s : ℝ)

/-- The divided critical angle used in the source's polynomial certificate. -/
noncomputable def dividedAngle (r s : ℕ) : ℝ :=
  ContinuousBranch.angle (parameter r s) / (s : ℝ)

/-- The root of the rational-parameter Chebyshev polynomial. -/
noncomputable def rootCos (r s : ℕ) : ℝ := Real.cos (dividedAngle r s)

/-- The cosine of the original critical angle. -/
noncomputable def criticalCos (r s : ℕ) : ℝ :=
  Real.cos (ContinuousBranch.angle (parameter r s))

theorem parameter_gt_two {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    2 < parameter r s := by
  unfold parameter
  apply (lt_div_iff₀ (show (0 : ℝ) < (s : ℝ) by exact_mod_cast hs)).2
  exact_mod_cast hrs

theorem denominator_lt_numerator {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    s < r := by omega

theorem numerator_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < r := by omega

theorem parameter_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < parameter r s := lt_trans (by norm_num) (parameter_gt_two hs hrs)

theorem denominator_mul_dividedAngle {r s : ℕ} (hs : 0 < s) :
    (s : ℝ) * dividedAngle r s = ContinuousBranch.angle (parameter r s) := by
  unfold dividedAngle
  field_simp [show (s : ℝ) ≠ 0 by exact_mod_cast hs.ne']

theorem numerator_mul_dividedAngle (r s : ℕ) :
    (r : ℝ) * dividedAngle r s =
      parameter r s * ContinuousBranch.angle (parameter r s) := by
  unfold dividedAngle parameter
  ring

theorem dividedAngle_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < dividedAngle r s := by
  exact div_pos (ContinuousBranch.angle_pos (parameter_gt_two hs hrs))
    (by exact_mod_cast hs)

theorem dividedAngle_le_angle {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    dividedAngle r s ≤ ContinuousBranch.angle (parameter r s) := by
  apply div_le_self (ContinuousBranch.angle_pos (parameter_gt_two hs hrs)).le
  exact_mod_cast (show 1 ≤ s by omega)

theorem dividedAngle_lt_half_pi {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    dividedAngle r s < Real.pi / 2 :=
  lt_of_le_of_lt (dividedAngle_le_angle hs hrs)
    (ContinuousBranch.angle_lt_half_pi (parameter_gt_two hs hrs))

theorem sin_dividedAngle_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < Real.sin (dividedAngle r s) := by
  apply Real.sin_pos_of_pos_of_lt_pi (dividedAngle_pos hs hrs)
  linarith [dividedAngle_lt_half_pi hs hrs, Real.pi_pos]

theorem rootCos_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < rootCos r s := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [dividedAngle_pos hs hrs, Real.pi_pos],
    dividedAngle_lt_half_pi hs hrs⟩

theorem rootCos_lt_one {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    rootCos r s < 1 := by
  simpa only [rootCos, Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := dividedAngle r s)
      (by norm_num) (by linarith [dividedAngle_lt_half_pi hs hrs, Real.pi_pos])
      (dividedAngle_pos hs hrs)

theorem criticalCos_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < criticalCos r s := by
  have hp := parameter_gt_two hs hrs
  have ha := (ContinuousBranch.angle_spec hp).1
  exact ContinuousBranch.cos_pos_on_domain hp ⟨ha.1.le, ha.2.le⟩

theorem criticalCos_lt_one {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    criticalCos r s < 1 :=
  ContinuousBranch.cos_lt_one_on_interior (parameter_gt_two hs hrs)
    (ContinuousBranch.angle_spec (parameter_gt_two hs hrs)).1

theorem criticalSin_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < Real.sin (ContinuousBranch.angle (parameter r s)) :=
  ContinuousBranch.sin_pos_on_interior (parameter_gt_two hs hrs)
    (ContinuousBranch.angle_spec (parameter_gt_two hs hrs)).1

theorem critical_rpow_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < criticalCos r s ^ parameter r s :=
  Real.rpow_pos_of_pos (criticalCos_pos hs hrs) _

end CF.P01.RationalParameter
