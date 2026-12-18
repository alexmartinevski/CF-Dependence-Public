import CF.P01.ContinuousBranch

/-!
# P01 A13: the real-parameter trial point

The definitions retain the source trial angle, trial value, and angular slope.
The elementary identities below apply throughout the existing real branch.
-/

namespace CF.P01.LargeParameter

open CF.P01.ContinuousBranch

noncomputable def alpha (p : ℝ) : ℝ := Real.pi / (p + 1)

noncomputable def trialValue (p : ℝ) : ℝ :=
  Real.cos (alpha p) + Real.rpow (Real.cos (alpha p)) p

noncomputable def trialSlope (p : ℝ) : ℝ := p * equation p (alpha p)

theorem alpha_pos {p : ℝ} (hp : 2 < p) : 0 < alpha p := lower_pos hp

theorem alpha_lt_upper {p : ℝ} (hp : 2 < p) : alpha p < Real.pi / p :=
  lower_lt_upper hp

theorem alpha_lt_angle {p : ℝ} (hp : 2 < p) : alpha p < angle p :=
  (angle_localized hp).1

theorem cos_alpha_pos {p : ℝ} (hp : 2 < p) : 0 < Real.cos (alpha p) :=
  cos_pos_on_domain hp ⟨(alpha_pos hp).le, (alpha_lt_upper hp).le⟩

theorem mul_alpha_eq_pi_sub {p : ℝ} (hp : p + 1 ≠ 0) :
    p * alpha p = Real.pi - alpha p := by
  unfold alpha
  field_simp [hp] <;> ring

theorem value_alpha {p : ℝ} (hp : 2 < p) : value p (alpha p) = trialValue p := by
  unfold value trialValue
  rw [mul_alpha_eq_pi_sub (by linarith), Real.cos_pi_sub]
  simp only [Real.rpow_eq_pow]
  ring

theorem trialSlope_eq {p : ℝ} (hp : 2 < p) :
    trialSlope p = p * Real.sin (alpha p) *
      (1 - Real.rpow (Real.cos (alpha p)) (p - 1)) := by
  unfold trialSlope equation denominator
  rw [mul_alpha_eq_pi_sub (by linarith), Real.sin_pi_sub]
  simp only [Real.rpow_eq_pow]
  ring

theorem trialSlope_pos {p : ℝ} (hp : 2 < p) : 0 < trialSlope p :=
  mul_pos (by linarith) (equation_lower_pos hp)

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.value_alpha
#print axioms CF.P01.LargeParameter.trialSlope_eq
