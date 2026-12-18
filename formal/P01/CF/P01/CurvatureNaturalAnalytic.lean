import CF.P01.CurvatureNaturalBase

/-!
# P01 A10: exact analytic natural bounds

This layer adds the source's exact Taylor and logarithmic comparisons. No
floating-point localization, interval arithmetic, or finite search is used.
-/

namespace CF.P01.Curvature

open Set
open CF.P01.ContinuousBranch

noncomputable def cosTaylorR (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x

theorem hasDerivAt_cosTaylorR (x : ℝ) :
    HasDerivAt cosTaylorR (-x + x ^ 3 / 6 + Real.sin x) x := by
  have h := ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).pow 2 |>.div_const 2))
    |>.add ((hasDerivAt_id x).pow 4 |>.div_const 24)
    |>.sub (Real.hasDerivAt_cos x)
  change HasDerivAt
    (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y) _ x at h
  change HasDerivAt
    (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
      (-x + x ^ 3 / 6 + Real.sin x) x
  apply h.congr_deriv
  simp only [id_eq]
  ring

theorem cosTaylorR_deriv_pos {x : ℝ} (hx : 0 < x) :
    0 < deriv cosTaylorR x := by
  rw [(hasDerivAt_cosTaylorR x).deriv]
  linarith [Real.sin_gt_sub_cube hx]

/-- Exact source Taylor comparison at one. -/
theorem cos_one_lt_thirteen_twenty_four : Real.cos 1 < 13 / 24 := by
  have hmono : StrictMonoOn cosTaylorR (Set.Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    · intro x _
      exact (hasDerivAt_cosTaylorR x).continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using hx
      exact cosTaylorR_deriv_pos hxi.1
  have h := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  dsimp [cosTaylorR] at h
  norm_num at h ⊢
  linarith

/-- The p=3 optimizer lies below one. -/
theorem angle_three_lt_one : angle 3 < 1 := by
  have hp : (2 : ℝ) < 3 := by norm_num
  have h1π : (1 : ℝ) < Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hc1 : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1π⟩
  have hca : 0 < Real.cos (angle 3) := branch_cos_pos hp
  have hc1sq : Real.cos 1 ^ 2 < 1 / 3 := by
    have h := cos_one_lt_thirteen_twenty_four
    nlinarith [sq_nonneg (13 / 24 - Real.cos 1)]
  by_contra hn
  have hle : 1 ≤ angle 3 := le_of_not_gt hn
  have hcos : Real.cos (angle 3) ≤ Real.cos 1 :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (by linarith [angle_lt_half_pi hp, Real.pi_pos]) hle
  have hsq : Real.cos (angle 3) ^ 2 ≤ Real.cos 1 ^ 2 := by
    nlinarith
  rw [angle_three_cos_sq] at hsq
  linarith

noncomputable def logTwoGap (x : ℝ) : ℝ :=
  Real.log x - 2 * (x - 1) / (x + 1)

theorem hasDerivAt_logTwoGap (x : ℝ) (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    HasDerivAt logTwoGap ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
  have hnum : HasDerivAt (fun y : ℝ => 2 * (y - 1)) 2 x := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id x).sub_const 1).const_mul 2)
  have hden : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
    simpa only [id_eq] using ((hasDerivAt_id x).add_const 1)
  have hrat : HasDerivAt (fun y : ℝ => 2 * (y - 1) / (y + 1))
      ((2 * (x + 1) - (2 * (x - 1)) * 1) / (x + 1) ^ 2) x :=
    hnum.div hden hx1
  have h := (Real.hasDerivAt_log hx).sub hrat
  unfold logTwoGap
  apply h.congr_deriv
  field_simp [hx, hx1]
  ring

/-- Exact natural lower bound used in the p>=3 curvature estimate. -/
theorem log_two_gt_two_thirds : 2 / 3 < Real.log 2 := by
  have hmono : StrictMonoOn logTwoGap (Set.Icc 1 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) 2)
    · intro x hx
      exact (hasDerivAt_logTwoGap x (by linarith [hx.1])
        (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo (1 : ℝ) 2 := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_logTwoGap x (by linarith [hxi.1])
        (by linarith [hxi.1])).deriv]
      exact div_pos (sq_pos_of_ne_zero (by linarith [hxi.1]))
        (mul_pos (by linarith [hxi.1]) (sq_pos_of_ne_zero (by linarith [hxi.1])))
  have h := hmono (show (1 : ℝ) ∈ Set.Icc 1 2 by norm_num)
    (show (2 : ℝ) ∈ Set.Icc 1 2 by norm_num) (by norm_num)
  dsimp [logTwoGap] at h
  norm_num at h ⊢
  linarith

end CF.P01.Curvature

#print axioms CF.P01.Curvature.cos_one_lt_thirteen_twenty_four
#print axioms CF.P01.Curvature.angle_three_lt_one
#print axioms CF.P01.Curvature.log_two_gt_two_thirds
