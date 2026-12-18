import CF.P01.GammaAngular
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# P01 A15: the small-shape Gamma estimate

Concavity of cosine followed by concavity and monotonicity of logarithm
gives the exact log-cos inequality, including alpha equal to one.
-/

open Set

namespace CF.P01.GammaDistance

theorem cos_mul_ge_rpow_of_small {α θ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    Real.cos θ ^ α ≤ Real.cos (α * θ) := by
  have hc := cos_pos_half_arc hθ
  have hzero : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have hθ' : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have hcos := strictConcaveOn_cos_Icc.concaveOn.2 hzero hθ'
    (sub_nonneg.mpr hα1) hα.le (show (1 - α) + α = 1 by ring)
  simp only [smul_eq_mul, Real.cos_zero, mul_one, mul_zero, zero_add] at hcos
  have hmix : 0 < 1 - α + α * Real.cos θ :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr hα1) (mul_pos hα hc)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show Real.cos θ ∈ Ioi 0 from hc)
    (sub_nonneg.mpr hα1) hα.le (show (1 - α) + α = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hlog
  have hlogcos : α * Real.log (Real.cos θ) ≤ Real.log (Real.cos (α * θ)) :=
    hlog.trans (Real.log_le_log hmix hcos)
  have he := Real.exp_le_exp.mpr hlogcos
  rw [Real.exp_log (hmix.trans_le hcos)] at he
  simpa only [Real.rpow_def_of_pos hc, mul_comm] using he

theorem angularSquare_le_one_sub_rpow_of_small {α θ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    angularSquare α θ ≤ 1 - Real.cos θ ^ (2 * α) := by
  have hc := cos_pos_half_arc hθ
  have hcomp := cos_mul_ge_rpow_of_small hα hα1 hθ
  have hnonneg := Real.rpow_pos_of_pos hc α
  have hmul := mul_le_mul_of_nonneg_left hcomp hnonneg.le
  have hpow : Real.cos θ ^ (2 * α) = (Real.cos θ ^ α) ^ 2 := by
    rw [mul_comm 2 α, Real.rpow_mul hc.le, Real.rpow_two]
  dsimp [angularSquare]
  rw [hpow]
  nlinarith

theorem angularSquare_lt_one_of_small {α θ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    angularSquare α θ < 1 := by
  have h := angularSquare_le_one_sub_rpow_of_small hα hα1 hθ
  have hp := Real.rpow_pos_of_pos (cos_pos_half_arc hθ) (2 * α)
  linarith

end CF.P01.GammaDistance
