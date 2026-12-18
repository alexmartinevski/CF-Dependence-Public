import CF.P01.ContinuousBranch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Ring.Pow

/-!
# P01 A12: exact inputs for the uniform approximation

The trial angle is the source angle `pi/(d+1)`.  All estimates below are
finite analytic inequalities.  In particular the rational lower bound for
`cos(pi/d)` uses the exact `d=4` value and `pi <= 4` for `d>=5`.
-/

namespace CF.P01.UniformApproximation

open Set
open CF.P01.ContinuousBranch

noncomputable def trialAngle (d : ℕ) : ℝ := Real.pi / ((d : ℝ) + 1)

noncomputable def trialConstant (d : ℕ) : ℝ :=
  Real.cos (trialAngle d) + Real.cos (trialAngle d) ^ d

theorem trialAngle_pos {d : ℕ} (hd : 3 ≤ d) : 0 < trialAngle d := by
  exact lower_pos (by exact_mod_cast (show 2 < d by omega))

theorem trialAngle_lt_upper {d : ℕ} (hd : 3 ≤ d) :
    trialAngle d < Real.pi / (d : ℝ) := by
  exact lower_lt_upper (by exact_mod_cast (show 2 < d by omega))

theorem trialAngle_lt_angle {d : ℕ} (hd : 3 ≤ d) :
    trialAngle d < angle (d : ℝ) := by
  exact (angle_localized (by exact_mod_cast (show 2 < d by omega))).1

theorem trial_phase_identity (d : ℕ) :
    (d : ℝ) * trialAngle d = Real.pi - trialAngle d := by
  have hden : (d : ℝ) + 1 ≠ 0 := by positivity
  unfold trialAngle
  field_simp [hden]
  ring

theorem value_trialAngle (d : ℕ) :
    value (d : ℝ) (trialAngle d) = trialConstant d := by
  rw [value_natCast]
  unfold scalarAngleValue trialConstant
  rw [trial_phase_identity, Real.cos_pi_sub]
  ring

theorem trialConstant_lt_constant {d : ℕ} (hd : 3 ≤ d) :
    trialConstant d < constant (d : ℝ) := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  rw [← value_trialAngle]
  exact value_lt_constant_of_ne hp
    ⟨(trialAngle_pos hd).le, (trialAngle_lt_upper hd).le⟩
    (trialAngle_lt_angle hd).ne

theorem trial_deficit_identity {d : ℕ} :
    trialAngle d - delta (d : ℝ) =
      (d : ℝ) * (angle (d : ℝ) - trialAngle d) := by
  have h := trial_phase_identity d
  unfold delta
  linarith

theorem trial_deficit_positive {d : ℕ} (hd : 3 ≤ d) :
    0 < trialAngle d - delta (d : ℝ) := by
  rw [trial_deficit_identity]
  exact mul_pos (by exact_mod_cast (show 0 < d by omega))
    (sub_pos.mpr (trialAngle_lt_angle hd))

theorem trial_deficit_ratio_identity {d : ℕ} :
    trialAngle d - delta (d : ℝ) =
      (d : ℝ) / ((d : ℝ) + 1) * (angle (d : ℝ) - delta (d : ℝ)) := by
  have hden : (d : ℝ) + 1 ≠ 0 := by positivity
  unfold trialAngle delta
  field_simp [hden]
  ring

/-- The finite-power gap bound, equivalently the finite geometric sum. -/
theorem finite_power_gap_le {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    1 - c ^ n ≤ (n : ℝ) * (1 - c) := by
  have h := one_add_mul_sub_le_pow (a := c) (by linarith : -1 ≤ c) n
  linarith

theorem nonnegative_power_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    c ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      c ^ n * c ≤ c ^ n * 1 :=
        mul_le_mul_of_nonneg_left hc1 (pow_nonneg hc0 n)
      _ = c ^ n := mul_one _
      _ ≤ 1 := ih

theorem power_le_square {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) : c ^ n ≤ c ^ 2 := by
  have hsplit : n = 2 + (n - 2) := by omega
  rw [hsplit, pow_add]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (nonnegative_power_le_one hc0 hc1 (n - 2))
      (sq_nonneg c)

/-- The cubic bound needed both at the trial point and at the optimizer. -/
theorem sine_power_gap_le {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2)
    (n : ℕ) :
    Real.sin t * (1 - Real.cos t ^ n) ≤ (n : ℝ) * t ^ 3 / 2 := by
  have hc0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htpi⟩
  have hs0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
  have hc1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    Real.sin t * (1 - Real.cos t ^ n) ≤
        Real.sin t * ((n : ℝ) * (1 - Real.cos t)) :=
      mul_le_mul_of_nonneg_left (finite_power_gap_le hc0 n) hs0
    _ ≤ t * ((n : ℝ) * (1 - Real.cos t)) :=
      mul_le_mul_of_nonneg_right (Real.sin_le ht0)
        (mul_nonneg hn (sub_nonneg.mpr hc1))
    _ ≤ t * ((n : ℝ) * (t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos hn) ht0
    _ = (n : ℝ) * t ^ 3 / 2 := by ring

theorem equation_natCast {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    equation (d : ℝ) t =
      Real.sin ((d : ℝ) * t) - Real.sin t * Real.cos t ^ (d - 1) := by
  have hcast : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]
    norm_num
  simp only [equation, denominator, hcast, Real.rpow_natCast]

/-- The original angular stationarity derivative, with natural powers. -/
theorem hasDerivAt_equation_natCast {d : ℕ} (hd : 2 ≤ d) (t : ℝ)
    (hc : 0 < Real.cos t) :
    HasDerivAt (equation (d : ℝ))
      ((d : ℝ) * Real.cos ((d : ℝ) * t) - Real.cos t ^ d +
        ((d : ℝ) - 1) * Real.sin t ^ 2 * Real.cos t ^ (d - 2)) t := by
  have hcast1 : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hcast2 : (d : ℝ) - 2 = ((d - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]
    norm_num
  have hpow : Real.cos t * Real.cos t ^ (d - 1) = Real.cos t ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  have h := hasDerivAt_equation (d : ℝ) t hc
  simpa only [hcast1, hcast2, Real.rpow_natCast, hpow] using h

/-- Exact source comparison at the upper endpoint. The dimension-four
boundary uses its exact value; all larger dimensions use `pi <= 4`. -/
theorem cos_upper_ge_ratio {d : ℕ} (hd : 4 ≤ d) :
    ((d : ℝ) - 1) / ((d : ℝ) + 1) ≤ Real.cos (Real.pi / (d : ℝ)) := by
  by_cases h4 : d = 4
  · subst d
    norm_num only [Nat.cast_ofNat]
    rw [Real.cos_pi_div_four]
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrat : (6 : ℝ) / 5 ≤ Real.sqrt 2 := by
      by_contra hn
      have hh : Real.sqrt 2 < 6 / 5 := lt_of_not_ge hn
      nlinarith
    nlinarith
  · have hd5 : 5 ≤ d := by omega
    have hp : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
    have hp0 : (0 : ℝ) < (d : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_nonneg, Real.pi_le_four]
    have hquad : 4 * ((d : ℝ) + 1) ≤ (d : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((d : ℝ) - 5)]
    have hdivide : Real.pi ^ 2 / (2 * (d : ℝ) ^ 2) ≤ 2 / ((d : ℝ) + 1) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * (d : ℝ) ^ 2) hp1).2
      have hmul := mul_le_mul_of_nonneg_right hpi2 hp1.le
      nlinarith
    have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (d : ℝ))
    have heq : (Real.pi / (d : ℝ)) ^ 2 / 2 =
        Real.pi ^ 2 / (2 * (d : ℝ) ^ 2) := by ring
    have hrat : ((d : ℝ) - 1) / ((d : ℝ) + 1) =
        1 - 2 / ((d : ℝ) + 1) := by
      field_simp [hp1.ne']
      ring
    rw [heq] at hcos
    rw [hrat]
    linarith

/-- The natural lower cosine bound that gives uniform angular coercivity. -/
theorem cos_trial_gt_three_quarters {d : ℕ} (hd : 4 ≤ d) :
    3 / 4 < Real.cos (trialAngle d) := by
  have hp : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha : trialAngle d ≤ Real.pi / 5 := by
    exact div_le_div_of_nonneg_left Real.pi_nonneg (by norm_num) (by linarith)
  have hmono : Real.cos (Real.pi / 5) ≤ Real.cos (trialAngle d) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (trialAngle_pos (by omega)).le
      (by linarith [Real.pi_pos]) ha
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hslt : 2 < Real.sqrt 5 := by
    by_contra hn
    have hh : Real.sqrt 5 ≤ 2 := le_of_not_gt hn
    nlinarith
  rw [Real.cos_pi_div_five] at hmono
  linarith

end CF.P01.UniformApproximation

#print axioms CF.P01.UniformApproximation.cos_upper_ge_ratio
#print axioms CF.P01.UniformApproximation.sine_power_gap_le
