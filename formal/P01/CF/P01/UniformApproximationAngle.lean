import CF.P01.UniformApproximationBase

/-!
# P01 A12: the uniform phase-deficit estimate

Stationarity and the finite-power gap give a cubic sine deficit.  The
mean-value theorem converts it into the exact source angular bound.
-/

namespace CF.P01.UniformApproximation

open Set
open CF.P01.ContinuousBranch

/-- A finite-interval tangent bound for sine in the first quadrant. -/
theorem cosine_mul_gap_le_sine_gap {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ Real.pi / 2) :
    Real.cos b * (b - a) ≤ Real.sin b - Real.sin a := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hab
    Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
  have hcos : Real.cos b ≤ Real.cos z :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_trans ha hz.1.le)
      (by linarith [Real.pi_pos]) hz.2.le
  rw [he] at hcos
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp hcos

/-- Stationarity supplies the exact cubic bound at the selected optimizer. -/
theorem stationary_sine_gap_le {d : ℕ} (hd : 3 ≤ d) :
    Real.sin (angle (d : ℝ)) - Real.sin (delta (d : ℝ)) ≤
      ((d : ℝ) - 1) * angle (d : ℝ) ^ 3 / 2 := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hcast : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  rw [sin_delta hp, hcast, Real.rpow_natCast]
  have h := sine_power_gap_le (angle_pos hp).le (angle_lt_half_pi hp).le (d - 1)
  nlinarith

/-- The lower cosine comparison holds at the optimizer itself. -/
theorem cos_angle_ge_ratio {d : ℕ} (hd : 4 ≤ d) :
    ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ Real.cos (angle (d : ℝ)) := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hc : Real.cos (Real.pi / (d : ℝ)) ≤ Real.cos (angle (d : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (angle_pos hp).le
      (by linarith [upper_lt_half_pi hp, Real.pi_pos]) (angle_spec hp).1.2.le
  exact (cos_upper_ge_ratio hd).trans hc

theorem angle_minus_delta_le_cubic {d : ℕ} (hd : 4 ≤ d) :
    angle (d : ℝ) - delta (d : ℝ) ≤
      ((d : ℝ) + 1) * angle (d : ℝ) ^ 3 / 2 := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hp1 : 0 < (d : ℝ) + 1 := by linarith
  have hpminus : 0 < (d : ℝ) - 1 := by linarith
  have hgap : 0 ≤ angle (d : ℝ) - delta (d : ℝ) :=
    sub_nonneg.mpr (delta_lt_angle hp).le
  have hsin := cosine_mul_gap_le_sine_gap (delta_pos hp).le
    (delta_lt_angle hp) (angle_lt_half_pi hp).le
  have hbound := stationary_sine_gap_le (show 3 ≤ d by omega)
  have hmul := mul_le_mul_of_nonneg_right (cos_angle_ge_ratio hd) hgap
  have hcombined :
      (((d : ℝ) - 1) / ((d : ℝ) + 1)) *
          (angle (d : ℝ) - delta (d : ℝ)) ≤
        ((d : ℝ) - 1) * angle (d : ℝ) ^ 3 / 2 :=
    hmul.trans (hsin.trans hbound)
  have hscaled :
      ((d : ℝ) - 1) * (angle (d : ℝ) - delta (d : ℝ)) ≤
        ((d : ℝ) - 1) * (((d : ℝ) + 1) * angle (d : ℝ) ^ 3 / 2) := by
    calc
      _ = ((d : ℝ) + 1) *
          ((((d : ℝ) - 1) / ((d : ℝ) + 1)) *
            (angle (d : ℝ) - delta (d : ℝ))) := by
        field_simp [hp1.ne'] <;> ring
      _ ≤ ((d : ℝ) + 1) *
          (((d : ℝ) - 1) * angle (d : ℝ) ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left hcombined hp1.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left hscaled hpminus

/-- The source uniform angular estimate, with its original coefficient. -/
theorem trial_deficit_le_pi_cube {d : ℕ} (hd : 4 ≤ d) :
    trialAngle d - delta (d : ℝ) ≤ Real.pi ^ 3 / (2 * (d : ℝ) ^ 2) := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hp0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hfactor : 0 ≤ (d : ℝ) / ((d : ℝ) + 1) := div_nonneg hp0.le hp1.le
  have hcube : angle (d : ℝ) ^ 3 ≤ (Real.pi / (d : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (angle_pos hp).le (angle_spec hp).1.2.le 3
  calc
    trialAngle d - delta (d : ℝ) =
        (d : ℝ) / ((d : ℝ) + 1) * (angle (d : ℝ) - delta (d : ℝ)) :=
      trial_deficit_ratio_identity
    _ ≤ (d : ℝ) / ((d : ℝ) + 1) *
        (((d : ℝ) + 1) * angle (d : ℝ) ^ 3 / 2) :=
      mul_le_mul_of_nonneg_left (angle_minus_delta_le_cubic hd) hfactor
    _ = (d : ℝ) * angle (d : ℝ) ^ 3 / 2 := by
      field_simp [hp1.ne'] <;> ring
    _ ≤ (d : ℝ) * (Real.pi / (d : ℝ)) ^ 3 / 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hp0.le)
        (by norm_num)
    _ = Real.pi ^ 3 / (2 * (d : ℝ) ^ 2) := by
      field_simp [hp0.ne'] <;> ring

theorem source_uniform_angle {d : ℕ} (hd : 4 ≤ d) :
    0 < trialAngle d - delta (d : ℝ) ∧
      trialAngle d - delta (d : ℝ) ≤ Real.pi ^ 3 / (2 * (d : ℝ) ^ 2) :=
  ⟨trial_deficit_positive (by omega), trial_deficit_le_pi_cube hd⟩

end CF.P01.UniformApproximation

#print axioms CF.P01.UniformApproximation.source_uniform_angle
