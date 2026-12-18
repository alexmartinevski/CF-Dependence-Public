import CF.P01.LargeParameterDefs
import CF.P01.LargeParameterTransfer
import CF.P01.SmallArgumentRemainders
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

/-!
# P01 A13: asymptotic expansions at the real trial point

The coefficients are extracted from exact small-argument remainders and real
powers written as exponentials of logarithms. All limits use the real parameter.
-/

namespace CF.P01.LargeParameter

open Filter Asymptotics
open scoped Topology

/-- Exponentiation preserves a first-order expansion with a quadratic error. -/
theorem exp_first_order_isBigO {f : ℝ → ℝ} {a : ℝ}
    (hf : (fun p => f p + a * (1 / p)) =O[atTop] (fun p => (1 / p) ^ 2))
    (hfo : f =O[atTop] (fun p => 1 / p)) :
    (fun p => Real.exp (f p) - (1 - a * (1 / p)))
      =O[atTop] (fun p => (1 / p) ^ 2) := by
  have ht : Tendsto f atTop (𝓝 0) :=
    hfo.trans_tendsto (by simpa only [one_div] using (tendsto_inv_atTop_zero :
      Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0)))
  have hc := ((exp_sub_one_sub_id_isBigO.comp_tendsto ht).trans (hfo.pow 2)).add hf
  exact hc.congr_left (fun p => by dsimp [Function.comp_def]; ring)

theorem log_cos_alpha_isBigO_inv_sq :
    (fun p : ℝ => Real.log (Real.cos (alpha p)))
      =O[atTop] (fun p => (1 / p) ^ 2) := by
  have hr := log_cos_alpha_add_pi_sq_mul_inv_sq_isBigO.trans
    (inv_pow_isBigO_of_le (by omega : 2 ≤ 3))
  have hm := isBigO_const_mul_self (-(Real.pi ^ 2 / 2))
    (fun p : ℝ => (1 / p) ^ 2) atTop
  exact (hr.add hm).congr_left (fun p => by ring)

/-- A fixed shift in the real exponent affects only the quadratic error. -/
theorem shifted_log_cos_alpha_expansion (c : ℝ) :
    (fun p : ℝ => (p - c) * Real.log (Real.cos (alpha p)) +
      (Real.pi ^ 2 / 2) * (1 / p)) =O[atTop] (fun p => (1 / p) ^ 2) := by
  have hm : (fun p : ℝ => p * (Real.log (Real.cos (alpha p)) +
      (Real.pi ^ 2 / 2) * (1 / p) ^ 2)) =O[atTop] (fun p => (1 / p) ^ 2) := by
    simpa only [pow_one] using parameter_pow_mul_isBigO_inv_pow (m := 1) (n := 2)
      log_cos_alpha_add_pi_sq_mul_inv_sq_isBigO
  have hb : (fun p : ℝ => p * Real.log (Real.cos (alpha p)) +
      (Real.pi ^ 2 / 2) * (1 / p)) =O[atTop] (fun p => (1 / p) ^ 2) := by
    refine hm.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    field_simp [hp.ne'] <;> ring
  exact (hb.sub (log_cos_alpha_isBigO_inv_sq.const_mul_left c)).congr_left
    (fun p => by ring)

theorem shifted_log_cos_alpha_isBigO_inv (c : ℝ) :
    (fun p : ℝ => (p - c) * Real.log (Real.cos (alpha p)))
      =O[atTop] (fun p => 1 / p) := by
  have h21 : (fun p : ℝ => (1 / p) ^ 2) =O[atTop] (fun p => 1 / p) := by
    simpa only [pow_one] using inv_pow_isBigO_of_le (by omega : 1 ≤ 2)
  have hr := (shifted_log_cos_alpha_expansion c).trans h21
  have hm := isBigO_const_mul_self (-(Real.pi ^ 2 / 2))
    (fun p : ℝ => 1 / p) atTop
  exact (hr.add hm).congr_left (fun p => by ring)

/-- The same leading real-power correction holds for every fixed exponent shift. -/
theorem trial_rpow_expansion (c : ℝ) :
    (fun p : ℝ => Real.rpow (Real.cos (alpha p)) (p - c) -
      (1 - (Real.pi ^ 2 / 2) * (1 / p)))
      =O[atTop] (fun p => (1 / p) ^ 2) := by
  have he := exp_first_order_isBigO (shifted_log_cos_alpha_expansion c)
    (shifted_log_cos_alpha_isBigO_inv c)
  refine he.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (cos_alpha_pos hp)]
  rw [mul_comm (p - c) (Real.log (Real.cos (alpha p)))]

theorem sin_alpha_isBigO_inv :
    (fun p : ℝ => Real.sin (alpha p)) =O[atTop] (fun p => 1 / p) := by
  have h21 : (fun p : ℝ => (1 / p) ^ 2) =O[atTop] (fun p => 1 / p) := by
    simpa only [pow_one] using inv_pow_isBigO_of_le (by omega : 1 ≤ 2)
  have hr := sin_alpha_sub_pi_mul_inv_isBigO.trans h21
  exact (hr.add (isBigO_const_mul_self Real.pi (fun p : ℝ => 1 / p) atTop)).congr_left
    (fun p => by ring)

/-- Exact source leading term of the angular slope at the real trial point. -/
theorem trialSlope_expansion :
    (fun p : ℝ => trialSlope p - (Real.pi ^ 3 / 2) * (1 / p))
      =O[atTop] (fun p => (1 / p) ^ 2) := by
  have hg : (fun p : ℝ =>
      (1 - Real.rpow (Real.cos (alpha p)) (p - 1)) -
        (Real.pi ^ 2 / 2) * (1 / p))
      =O[atTop] (fun p => (1 / p) ^ 2) :=
    ((trial_rpow_expansion 1).neg_left).congr_left (fun p => by ring)
  have hprod := multiply_leading_expansions (m := 1) (n := 1)
    (by simpa only [pow_one] using sin_alpha_sub_pi_mul_inv_isBigO)
    (by simpa only [pow_one] using hg)
  have hm := parameter_pow_mul_isBigO_inv_pow (m := 1) (n := 2) hprod
  norm_num only [pow_one] at hm
  refine hm.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
  rw [trialSlope_eq hp]
  field_simp [show p ≠ 0 by linarith] <;> ring

/-- Exact source leading term of the real trial value. -/
theorem trialValue_expansion :
    (fun p : ℝ => trialValue p - (2 - (Real.pi ^ 2 / 2) * (1 / p)))
      =O[atTop] (fun p => (1 / p) ^ 2) := by
  have h := cos_alpha_sub_one_isBigO.add (trial_rpow_expansion 0)
  apply h.congr_left
  intro p
  unfold trialValue
  simp only [sub_zero]
  ring

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.trial_rpow_expansion
#print axioms CF.P01.LargeParameter.trialSlope_expansion
#print axioms CF.P01.LargeParameter.trialValue_expansion
