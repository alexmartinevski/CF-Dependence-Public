import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# P01 A4: the sharp logarithmic auxiliary bound, with its equality case

The exact constant is retained. The proof uses log x <= x-1 at exp(-1)/c,
not a numerical optimization and not the weaker uniform constant 1/2.
The statement is valid on the whole positive half-line.
-/

namespace CF.P01

/-- The exact bound holds for every positive c, not just c < 1. -/
theorem neg_mul_log_le_exp_neg_one {c : ℝ} (hc : 0 < c) :
    -c * Real.log c ≤ Real.exp (-1) := by
  have hp : 0 < Real.exp (-1) / c := div_pos (Real.exp_pos _) hc
  have hlog : Real.log (Real.exp (-1) / c) = -1 - Real.log c := by
    rw [Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_exp]
  have h := Real.log_le_sub_one_of_pos hp
  rw [hlog] at h
  have hm := mul_le_mul_of_nonneg_right h hc.le
  have hd : (Real.exp (-1) / c) * c = Real.exp (-1) :=
    div_mul_cancel₀ _ hc.ne'
  nlinarith

/-- Strictness away from the unique maximizer. -/
theorem neg_mul_log_lt_exp_neg_one {c : ℝ} (hc : 0 < c)
    (hne : c ≠ Real.exp (-1)) :
    -c * Real.log c < Real.exp (-1) := by
  have hp : 0 < Real.exp (-1) / c := div_pos (Real.exp_pos _) hc
  have hn : Real.exp (-1) / c ≠ 1 := by
    intro h
    have he := (div_eq_one_iff_eq hc.ne').mp h
    exact hne he.symm
  have hlog : Real.log (Real.exp (-1) / c) = -1 - Real.log c := by
    rw [Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_exp]
  have h := Real.log_lt_sub_one_of_pos hp hn
  rw [hlog] at h
  have hm := mul_lt_mul_of_pos_right h hc
  have hd : (Real.exp (-1) / c) * c = Real.exp (-1) :=
    div_mul_cancel₀ _ hc.ne'
  nlinarith

/-- Full equality characterization, retained independently of its consumers. -/
theorem neg_mul_log_eq_exp_neg_one_iff {c : ℝ} (hc : 0 < c) :
    -c * Real.log c = Real.exp (-1) ↔ c = Real.exp (-1) := by
  constructor
  · intro he
    by_contra hn
    exact (neg_mul_log_lt_exp_neg_one hc hn).ne he
  · rintro rfl
    rw [Real.log_exp]
    ring

/-- Literal 1/e form of the sharp bound. -/
theorem neg_mul_log_le_inv_exp_one {c : ℝ} (hc : 0 < c) :
    -c * Real.log c ≤ 1 / Real.exp 1 := by
  simpa only [Real.exp_neg, one_div] using neg_mul_log_le_exp_neg_one hc

/-- Literal 1/e form of the equality case. -/
theorem neg_mul_log_eq_inv_exp_one_iff {c : ℝ} (hc : 0 < c) :
    -c * Real.log c = 1 / Real.exp 1 ↔ c = 1 / Real.exp 1 := by
  simpa only [Real.exp_neg, one_div] using neg_mul_log_eq_exp_neg_one_iff hc

/-- The maximizing point lies in the source interval (0,1). -/
theorem exp_neg_one_mem_unit_interval :
    0 < Real.exp (-1) ∧ Real.exp (-1) < 1 := by
  constructor
  · exact Real.exp_pos _
  · exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- Attainment and global bound together: a genuine maximum, not just a supremum. -/
theorem neg_mul_log_maximum_on_unit_interval :
    ∃ c : ℝ, (0 < c ∧ c < 1) ∧
      -c * Real.log c = 1 / Real.exp 1 ∧
      ∀ x : ℝ, 0 < x → x < 1 → -x * Real.log x ≤ -c * Real.log c := by
  refine ⟨Real.exp (-1), exp_neg_one_mem_unit_interval, ?_, ?_⟩
  · exact (neg_mul_log_eq_inv_exp_one_iff (Real.exp_pos _)).mpr (by
      simp only [Real.exp_neg, one_div])
  · intro x hx _
    rw [Real.log_exp]
    nlinarith [neg_mul_log_le_exp_neg_one hx]

end CF.P01
