import CF.P01.CurvatureLargeP

/-!
# P01 A10: exact geometry on 2 < p < 3

This module isolates the sharp trigonometric estimates used in the monotonicity
of `Psi`.  All constants are exact; no numerical localization is used.
-/

namespace CF.P01.Curvature

open Set
open CF.P01.ContinuousBranch

/-- The optimizer angle is strictly above its p=3 value on the small-p branch. -/
theorem angle_three_lt_angle {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    angle 3 < angle p := by
  exact strictAntiOn_angle
    (show p ∈ Set.Ioi 2 by exact hp)
    (show (3 : ℝ) ∈ Set.Ioi 2 by norm_num) hp3

/-- The cosine coordinate is bounded by its exact p=3 value. -/
theorem cos_angle_sq_le_one_third {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    Real.cos (angle p) ^ 2 ≤ 1 / 3 := by
  have h3 : (2 : ℝ) < 3 := by norm_num
  have hcos : Real.cos (angle p) ≤ Real.cos (angle 3) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (angle_pos h3).le
      (by linarith [angle_lt_half_pi hp, Real.pi_pos])
      (angle_three_lt_angle hp hp3).le
  have hc0 : 0 ≤ Real.cos (angle p) := (branch_cos_pos hp).le
  have hc30 : 0 ≤ Real.cos (angle 3) := (branch_cos_pos h3).le
  nlinarith [angle_three_cos_sq]

/-- The sine coordinate is strictly above its exact p=3 value. -/
theorem two_thirds_lt_sin_angle_sq {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    2 / 3 < Real.sin (angle p) ^ 2 := by
  have h3 : (2 : ℝ) < 3 := by norm_num
  have hsin : Real.sin (angle 3) < Real.sin (angle p) :=
    Real.strictMonoOn_sin
      ⟨by linarith [angle_pos h3, Real.pi_pos], (angle_lt_half_pi h3).le⟩
      ⟨by linarith [angle_pos hp, Real.pi_pos], (angle_lt_half_pi hp).le⟩
      (angle_three_lt_angle hp hp3)
  have hs0 : 0 ≤ Real.sin (angle 3) := (branch_sin_pos h3).le
  have hsp0 : 0 ≤ Real.sin (angle p) := (branch_sin_pos hp).le
  nlinarith [angle_three_sin_sq]

theorem four_fifths_lt_sin_angle {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    4 / 5 < Real.sin (angle p) := by
  have hsq := two_thirds_lt_sin_angle_sq hp hp3
  have hs0 := (branch_sin_pos hp).le
  nlinarith

/-- The mixed sine-cosine product has the exact small-p upper bound. -/
theorem sin_mul_cos_sq_le_two_ninths {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    (Real.sin (angle p) * Real.cos (angle p)) ^ 2 ≤ 2 / 9 := by
  let c := Real.cos (angle p)
  let s := Real.sin (angle p)
  have hc2 : c ^ 2 ≤ 1 / 3 := by
    dsimp [c]
    exact cos_angle_sq_le_one_third hp hp3
  have hc20 : 0 ≤ c ^ 2 := sq_nonneg c
  have hfac : 0 ≤ (1 / 3 - c ^ 2) * (2 / 3 - c ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hcircle : s ^ 2 = 1 - c ^ 2 := by
    dsimp [s, c]
    nlinarith [Real.sin_sq_add_cos_sq (angle p)]
  rw [mul_pow, hcircle]
  nlinarith

/-- Consequently `sin(theta) cos(theta) <= sqrt(2)/3`. -/
theorem sin_mul_cos_le_sqrt_two_div_three {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    Real.sin (angle p) * Real.cos (angle p) ≤ Real.sqrt 2 / 3 := by
  have hsq := sin_mul_cos_sq_le_two_ninths hp hp3
  have hs := branch_sin_pos hp
  have hc := branch_cos_pos hp
  have hq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The phase deficit sine is strictly below the mixed angular product. -/
theorem sin_delta_lt_sin_mul_cos {p : ℝ} (hp : 2 < p) :
    Real.sin (delta p) < Real.sin (angle p) * Real.cos (angle p) := by
  have hs := branch_sin_pos hp
  have hc := branch_cos_pos hp
  have hc1 := cos_lt_one_on_interior hp (angle_spec hp).1
  have hpow : Real.cos (angle p) ^ (p - 1) < Real.cos (angle p) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt hc hc1 (by linarith : (1 : ℝ) < p - 1)
  rw [sin_delta hp]
  exact mul_lt_mul_of_pos_left hpow hs

/-- The exact phase-square estimate behind tan(delta)^2 <= 2/7. -/
theorem sin_delta_sq_le_two_ninths {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    Real.sin (delta p) ^ 2 ≤ 2 / 9 := by
  have hlt := sin_delta_lt_sin_mul_cos hp
  have hsd0 : 0 ≤ Real.sin (delta p) :=
    (Real.sin_pos_of_pos_of_lt_pi (delta_pos hp)
      (by linarith [delta_lt_sixth_pi hp, Real.pi_pos])).le
  have hsc0 : 0 ≤ Real.sin (angle p) * Real.cos (angle p) :=
    mul_nonneg (branch_sin_pos hp).le (branch_cos_pos hp).le
  have hsq : Real.sin (delta p) ^ 2 <
      (Real.sin (angle p) * Real.cos (angle p)) ^ 2 := by
    nlinarith
  exact hsq.le.trans (sin_mul_cos_sq_le_two_ninths hp hp3)

/-- The cosine of the deficit is bounded below by sqrt(7)/3. -/
theorem sqrt_seven_div_three_le_cos_delta {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    Real.sqrt 7 / 3 ≤ Real.cos (delta p) := by
  have hsin2 := sin_delta_sq_le_two_ninths hp hp3
  have hcircle := Real.sin_sq_add_cos_sq (delta p)
  have hcos0 := (delta_cos_pos hp).le
  have hq0 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
  have hq2 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Exact tangent-square bound on the small-p branch. -/
theorem tan_delta_sq_le_two_sevenths {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    Real.tan (delta p) ^ 2 ≤ 2 / 7 := by
  have hd := delta_cos_pos hp
  have hsin2 := sin_delta_sq_le_two_ninths hp hp3
  have hcircle := Real.sin_sq_add_cos_sq (delta p)
  rw [Real.tan_eq_sin_div_cos, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  nlinarith

/-- Exact quotient estimate used in the derivative of `Psi`. -/
theorem tan_delta_div_sin_cos_le_three_div_sqrt_seven {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    Real.tan (delta p) /
        (Real.sin (angle p) * Real.cos (angle p)) ≤
      3 / Real.sqrt 7 := by
  have hs := branch_sin_pos hp
  have hc := branch_cos_pos hp
  have hd := delta_cos_pos hp
  have hq : 0 < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  have hsin := (sin_delta_lt_sin_mul_cos hp).le
  have hrec : 1 / Real.cos (delta p) ≤ 3 / Real.sqrt 7 := by
    apply (div_le_div_iff₀ hd hq).2
    have hlow := sqrt_seven_div_three_le_cos_delta hp hp3
    nlinarith
  rw [Real.tan_eq_sin_div_cos]
  calc
    (Real.sin (delta p) / Real.cos (delta p)) /
        (Real.sin (angle p) * Real.cos (angle p)) =
      (Real.sin (delta p) /
        (Real.sin (angle p) * Real.cos (angle p))) /
        Real.cos (delta p) := by ring
    _ ≤ 1 / Real.cos (delta p) := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact (div_le_one (mul_pos hs hc)).2 hsin
    _ ≤ 3 / Real.sqrt 7 := hrec

end CF.P01.Curvature

#print axioms CF.P01.Curvature.cos_angle_sq_le_one_third
#print axioms CF.P01.Curvature.sin_mul_cos_le_sqrt_two_div_three
#print axioms CF.P01.Curvature.tan_delta_sq_le_two_sevenths
#print axioms CF.P01.Curvature.tan_delta_div_sin_cos_le_three_div_sqrt_seven
