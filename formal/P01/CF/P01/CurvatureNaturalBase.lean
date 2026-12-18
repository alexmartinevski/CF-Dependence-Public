import CF.P01.CurvatureFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# P01 A9: exact p=3 geometry and natural algebraic estimates

This first natural-constant layer contains no decimal or interval evidence.
-/

namespace CF.P01.Curvature

open Set
open CF.P01.ContinuousBranch

/-- Exact stationary geometry at the natural split point p=3. -/
theorem angle_three_cos_sq : Real.cos (angle 3) ^ 2 = 1 / 3 := by
  have hp : (2 : ℝ) < 3 := by norm_num
  have hs : 0 < Real.sin (angle 3) := branch_sin_pos hp
  have hstat := stationary_angle hp
  have hpow : Real.cos (angle 3) ^ ((3 : ℝ) - 1) = Real.cos (angle 3) ^ 2 := by
    norm_num [Real.rpow_two]
  rw [Real.sin_three_mul, hpow] at hstat
  have hfactor : Real.sin (angle 3) *
      (3 - 4 * Real.sin (angle 3) ^ 2 - Real.cos (angle 3) ^ 2) = 0 := by
    nlinarith
  have hz : 3 - 4 * Real.sin (angle 3) ^ 2 - Real.cos (angle 3) ^ 2 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hs.ne'
  nlinarith [Real.sin_sq_add_cos_sq (angle 3)]

theorem angle_three_sin_sq : Real.sin (angle 3) ^ 2 = 2 / 3 := by
  nlinarith [angle_three_cos_sq, Real.sin_sq_add_cos_sq (angle 3)]

theorem angle_three_lt_pi_div_three : angle 3 < Real.pi / 3 := by
  exact (angle_localized (by norm_num : (2 : ℝ) < 3)).2

theorem angle_three_gt_pi_div_four : Real.pi / 4 < angle 3 := by
  have hp : (2 : ℝ) < 3 := by norm_num
  by_contra hn
  have hle : angle 3 ≤ Real.pi / 4 := le_of_not_gt hn
  have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (angle 3) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (angle_pos hp).le
      (by linarith [Real.pi_pos]) hle
  have hq : (1 : ℝ) / 2 ≤ Real.cos (angle 3) ^ 2 := by
    rw [Real.cos_pi_div_four] at hcos
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hc0 : 0 ≤ Real.cos (angle 3) := (branch_cos_pos hp).le
    nlinarith
  rw [angle_three_cos_sq] at hq
  norm_num at hq

/-- Natural cubic maximum, retained as a separate reusable theorem. -/
theorem mul_one_sub_sq_le_four_div_twenty_seven {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (1 - x) ^ 2 ≤ 4 / 27 := by
  have hfac : 0 ≤ (4 - 3 * x) * (3 * x - 1) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- The second natural maximum in the source proof. -/
theorem c_mul_one_sub_sq_le_two_div_three_sqrt_three {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (1 - c ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have hx0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hx1 : c ^ 2 ≤ 1 := by nlinarith
  have hpoly := mul_one_sub_sq_le_four_div_twenty_seven hx0 hx1
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (c * (1 - c ^ 2)) ^ 2 ≤ (2 / (3 * Real.sqrt 3)) ^ 2 := by
    field_simp [hsqrt0.ne']
    nlinarith
  have hl : 0 ≤ c * (1 - c ^ 2) := mul_nonneg hc0 (by nlinarith)
  have hr : 0 ≤ 2 / (3 * Real.sqrt 3) := by positivity
  nlinarith

theorem sqrt_three_half_add_ninth_lt_one :
    Real.sqrt 3 / 2 + 1 / 9 < 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith

theorem twenty_five_sqrt_seven_gt_sixty_three :
    63 < 25 * Real.sqrt 7 := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
  nlinarith

end CF.P01.Curvature

#print axioms CF.P01.Curvature.angle_three_cos_sq
#print axioms CF.P01.Curvature.angle_three_gt_pi_div_four
#print axioms CF.P01.Curvature.mul_one_sub_sq_le_four_div_twenty_seven
#print axioms CF.P01.Curvature.c_mul_one_sub_sq_le_two_div_three_sqrt_three
