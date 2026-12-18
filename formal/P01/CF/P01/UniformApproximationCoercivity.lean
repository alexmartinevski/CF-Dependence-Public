import CF.P01.UniformApproximationBase

/-!
# P01 A12: uniform angular coercivity and the trial slope

The negative second derivative is bounded uniformly on the complete source
interval `[pi/(d+1), pi/d]`, not only at its stationary point.
-/

namespace CF.P01.UniformApproximation

open Set
open CF.P01.ContinuousBranch

noncomputable def trialSlope (d : ℕ) : ℝ :=
  (d : ℝ) * equation (d : ℝ) (trialAngle d)

theorem sine_square_power_le_quarter {d : ℕ} (hd : 4 ≤ d) {t : ℝ}
    (hc : 0 ≤ Real.cos t) :
    Real.sin t ^ 2 * Real.cos t ^ (d - 2) ≤ 1 / 4 := by
  have hpow := power_le_square hc (Real.cos_le_one t) (by omega : 2 ≤ d - 2)
  have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (Real.sin t))
  have hcircle := congrArg (fun z : ℝ => z * Real.sin t ^ 2)
    (Real.sin_sq_add_cos_sq t)
  have hquarter : Real.sin t ^ 2 * Real.cos t ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.sin t ^ 2 - 1 / 2)]
  exact hmul.trans hquarter

theorem phase_on_trial_interval {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Icc (trialAngle d) (Real.pi / (d : ℝ))) :
    Real.pi - (d : ℝ) * t ∈ Icc 0 (trialAngle d) := by
  have hp0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hu := (le_div_iff₀ hp0).mp ht.2
  have hl := mul_le_mul_of_nonneg_left ht.1 hp0.le
  have he := trial_phase_identity d
  constructor <;> nlinarith

/-- Exact coercivity, equivalent to `-F_theta_theta/d > d/2`. -/
theorem equation_deriv_lt_neg_half {d : ℕ} (hd : 4 ≤ d) {t : ℝ}
    (ht : t ∈ Icc (trialAngle d) (Real.pi / (d : ℝ))) :
    deriv (equation (d : ℝ)) t < -(d : ℝ) / 2 := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hp0 : (0 : ℝ) < (d : ℝ) := by linarith
  have ht0 : 0 ≤ t := le_trans (trialAngle_pos (by omega)).le ht.1
  have hc : 0 < Real.cos t := cos_pos_on_domain hp ⟨ht0, ht.2⟩
  let u : ℝ := Real.pi - (d : ℝ) * t
  have hu : u ∈ Icc 0 (trialAngle d) := phase_on_trial_interval (by omega) ht
  have haPi : trialAngle d ≤ Real.pi := by
    have ha := trialAngle_lt_upper (show 3 ≤ d by omega)
    linarith [upper_lt_half_pi hp, Real.pi_pos]
  have hcosu : Real.cos (trialAngle d) ≤ Real.cos u :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu.1 haPi hu.2
  have hcosu3 : 3 / 4 < Real.cos u :=
    lt_of_lt_of_le (cos_trial_gt_three_quarters hd) hcosu
  have hphase : Real.cos ((d : ℝ) * t) = -Real.cos u := by
    dsimp [u]
    rw [Real.cos_pi_sub]
    ring
  have hquarter := sine_square_power_le_quarter hd hc.le
  have hterm := mul_le_mul_of_nonneg_left hquarter (by linarith : 0 ≤ (d : ℝ) - 1)
  have hphaseLower := mul_lt_mul_of_pos_left hcosu3 hp0
  rw [(hasDerivAt_equation_natCast (by omega : 2 ≤ d) t hc).deriv, hphase]
  nlinarith [pow_nonneg hc.le d]

theorem trialSlope_eq {d : ℕ} (hd : 1 ≤ d) :
    trialSlope d =
      (d : ℝ) * (Real.sin (trialAngle d) *
        (1 - Real.cos (trialAngle d) ^ (d - 1))) := by
  unfold trialSlope
  rw [equation_natCast hd, trial_phase_identity, Real.sin_pi_sub]
  ring

theorem trialSlope_pos {d : ℕ} (hd : 3 ≤ d) : 0 < trialSlope d := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  exact mul_pos (by linarith) (equation_lower_pos hp)

/-- The source trial slope has the exact dimension-uniform cubic bound. -/
theorem trialSlope_lt_pi_cube {d : ℕ} (hd : 4 ≤ d) :
    trialSlope d < Real.pi ^ 3 / (2 * (d : ℝ)) := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hp0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have ha0 := trialAngle_pos (show 3 ≤ d by omega)
  have haHalf : trialAngle d ≤ Real.pi / 2 :=
    (lt_trans (trialAngle_lt_upper (by omega)) (upper_lt_half_pi hp)).le
  have hbound := sine_power_gap_le ha0.le haHalf (d - 1)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  rw [hcast] at hbound
  have hrat : (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1) ^ 3 <
      1 / (d : ℝ) := by
    apply (div_lt_div_iff₀ (pow_pos hp1 3) hp0).2
    nlinarith [sq_nonneg (d : ℝ)]
  calc
    trialSlope d ≤ (d : ℝ) * (((d : ℝ) - 1) * trialAngle d ^ 3 / 2) := by
      rw [trialSlope_eq (by omega : 1 ≤ d)]
      exact mul_le_mul_of_nonneg_left hbound hp0.le
    _ = (Real.pi ^ 3 / 2) *
        ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1) ^ 3) := by
      unfold trialAngle
      field_simp [hp1.ne'] <;> ring
    _ < (Real.pi ^ 3 / 2) * (1 / (d : ℝ)) :=
      mul_lt_mul_of_pos_left hrat (by positivity)
    _ = Real.pi ^ 3 / (2 * (d : ℝ)) := by ring

end CF.P01.UniformApproximation

#print axioms CF.P01.UniformApproximation.equation_deriv_lt_neg_half
#print axioms CF.P01.UniformApproximation.trialSlope_lt_pi_cube
