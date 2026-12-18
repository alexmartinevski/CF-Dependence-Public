import CF.P01.LargeParameterDefs
import CF.P01.LargeParameterTransfer
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Trigonometric

/-!
# P01 A13: exact small-argument remainders

The sine, cosine, logarithm, and exponential estimates retain their analytic
remainder orders. They are then transported to the real trial angle at infinity.
-/

namespace CF.P01.LargeParameter

open Filter Asymptotics
open scoped Topology

theorem sin_sub_id_isBigO :
    (fun t : ℝ => Real.sin t - t) =O[𝓝 0] (fun t => t ^ 3) := by
  apply IsBigO.of_bound (1 / 6)
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs, abs_pow, abs_sub_comm, div_eq_mul_inv, one_mul, mul_comm]
      using Real.abs_sub_sin_le t

theorem cos_sub_quadratic_isBigO :
    (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) =O[𝓝 0] (fun t => t ^ 4) := by
  apply IsBigO.of_bound (5 / 96)
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)] with t ht
  simpa only [Real.norm_eq_abs, abs_pow, mul_comm] using
    Real.cos_bound (abs_lt.mpr ht).le

theorem one_sub_cos_isBigO :
    (fun t : ℝ => 1 - Real.cos t) =O[𝓝 0] (fun t => t ^ 2) := by
  apply IsBigO.of_bound (1 / 2)
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one t)), abs_of_nonneg (sq_nonneg t)]
    have h := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith

theorem log_one_sub_add_isBigO :
    (fun t : ℝ => Real.log (1 - t) + t) =O[𝓝 0] (fun t => t ^ 2) := by
  apply IsBigO.of_bound 2
  filter_upwards [Ioo_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have ht' : |t| < 1 / 2 := abs_lt.mpr ht
  have hden : 0 < 1 - |t| := by linarith
  have h := Real.abs_log_sub_add_sum_range_le (by linarith : |t| < 1) 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h
  calc
    ‖Real.log (1 - t) + t‖ = |t + Real.log (1 - t)| := by
      rw [Real.norm_eq_abs, add_comm]
    _ ≤ |t| ^ 2 / (1 - |t|) := h
    _ ≤ 2 * |t| ^ 2 := by
      apply (div_le_iff₀ hden).2
      have hm := mul_nonneg (sq_nonneg |t|)
        (show 0 ≤ 1 - 2 * |t| by linarith)
      nlinarith
    _ = 2 * ‖t ^ 2‖ := by rw [Real.norm_eq_abs, abs_pow]

theorem log_cos_add_half_sq_isBigO :
    (fun t : ℝ => Real.log (Real.cos t) + t ^ 2 / 2) =O[𝓝 0]
      (fun t => t ^ 4) := by
  have ht : Tendsto (fun t : ℝ => 1 - Real.cos t) (𝓝 0) (𝓝 0) := by
    simpa only [Real.cos_zero, sub_self] using
      (Real.continuous_cos.tendsto (0 : ℝ)).const_sub 1
  have hl : (fun t : ℝ => Real.log (Real.cos t) + (1 - Real.cos t)) =O[𝓝 0]
      (fun t => (1 - Real.cos t) ^ 2) := by
    simpa only [Function.comp_def, sub_sub_cancel] using
      log_one_sub_add_isBigO.comp_tendsto ht
  have hp : (fun t : ℝ => (1 - Real.cos t) ^ 2) =O[𝓝 0]
      (fun t => t ^ 4) :=
    (one_sub_cos_isBigO.pow 2).congr_right (fun t => by ring)
  exact ((hl.trans hp).add cos_sub_quadratic_isBigO).congr_left (fun t => by ring)

theorem exp_sub_one_sub_id_isBigO :
    (fun t : ℝ => Real.exp t - 1 - t) =O[𝓝 0] (fun t => t ^ 2) := by
  have h := Real.exp_sub_sum_range_isBigO_pow 2
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, sub_sub]
    using h

theorem alpha_isBigO_inv :
    alpha =O[atTop] (fun p : ℝ => 1 / p) := by
  apply IsBigO.of_bound Real.pi
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
  have hp0 : 0 < p := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (alpha_pos hp).le,
    abs_of_nonneg (one_div_pos.mpr hp0).le]
  simpa only [alpha, div_eq_mul_inv, one_mul] using
    (div_le_div_of_nonneg_left Real.pi_pos.le hp0 (show p ≤ p + 1 by linarith))

theorem alpha_tendsto_zero : Tendsto alpha atTop (𝓝 0) := by
  apply alpha_isBigO_inv.trans_tendsto
  simpa only [one_div] using
    (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0))

theorem alpha_sub_pi_mul_inv_isBigO :
    (fun p : ℝ => alpha p - Real.pi * (1 / p)) =O[atTop]
      (fun p => (1 / p) ^ 2) := by
  have h : (fun p : ℝ => -(alpha p * (1 / p))) =O[atTop]
      (fun p => (1 / p) ^ 2) :=
    ((alpha_isBigO_inv.mul (isBigO_refl (fun p : ℝ => 1 / p) atTop)).neg_left).congr_right
      (fun p => by ring)
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
  unfold alpha
  field_simp [show p ≠ 0 by linarith, show p + 1 ≠ 0 by linarith] <;> ring

theorem sin_alpha_sub_pi_mul_inv_isBigO :
    (fun p : ℝ => Real.sin (alpha p) - Real.pi * (1 / p)) =O[atTop]
      (fun p => (1 / p) ^ 2) := by
  have hs : (fun p : ℝ => Real.sin (alpha p) - alpha p) =O[atTop]
      (fun p => (1 / p) ^ 3) :=
    (sin_sub_id_isBigO.comp_tendsto alpha_tendsto_zero).trans (alpha_isBigO_inv.pow 3)
  exact ((hs.trans (inv_pow_isBigO_of_le (by omega : 2 ≤ 3))).add
    alpha_sub_pi_mul_inv_isBigO).congr_left (fun p => by ring)

theorem alpha_sq_sub_pi_sq_mul_inv_sq_isBigO :
    (fun p : ℝ => alpha p ^ 2 - Real.pi ^ 2 * (1 / p) ^ 2) =O[atTop]
      (fun p => (1 / p) ^ 3) := by
  have hs : (fun p : ℝ => alpha p + Real.pi * (1 / p)) =O[atTop]
      (fun p => 1 / p) :=
    alpha_isBigO_inv.add ((isBigO_refl (fun p : ℝ => 1 / p) atTop).const_mul_left Real.pi)
  exact (alpha_sub_pi_mul_inv_isBigO.mul hs).congr
    (fun p => by ring) (fun p => by ring)

theorem log_cos_alpha_add_pi_sq_mul_inv_sq_isBigO :
    (fun p : ℝ => Real.log (Real.cos (alpha p)) +
      (Real.pi ^ 2 / 2) * (1 / p) ^ 2) =O[atTop]
      (fun p => (1 / p) ^ 3) := by
  have hl : (fun p : ℝ => Real.log (Real.cos (alpha p)) + alpha p ^ 2 / 2)
      =O[atTop] (fun p => (1 / p) ^ 4) :=
    (log_cos_add_half_sq_isBigO.comp_tendsto alpha_tendsto_zero).trans
      (alpha_isBigO_inv.pow 4)
  exact ((hl.trans (inv_pow_isBigO_of_le (by omega : 3 ≤ 4))).sub
    (alpha_sq_sub_pi_sq_mul_inv_sq_isBigO.const_mul_left (1 / 2))).congr_left
      (fun p => by ring)

theorem cos_alpha_sub_one_isBigO :
    (fun p : ℝ => Real.cos (alpha p) - 1) =O[atTop]
      (fun p => (1 / p) ^ 2) := by
  exact (((one_sub_cos_isBigO.comp_tendsto alpha_tendsto_zero).trans
    (alpha_isBigO_inv.pow 2)).neg_left).congr_left
      (fun p => by simp only [Function.comp_def]; ring)

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.log_cos_add_half_sq_isBigO
#print axioms CF.P01.LargeParameter.log_cos_alpha_add_pi_sq_mul_inv_sq_isBigO
