import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Analytic remainders for the four-term expansion. No remainder is
postulated: cosine uses Taylor's theorem and logarithm its exact bound. -/
namespace CF.P01.FourTermLocalTaylor
open Filter Asymptotics
open scoped Topology

theorem pow_isBigO {m n : ℕ} (h : m ≤ n) :
    (fun x : ℝ => x^n) =O[𝓝 0] (fun x => x^m) := by
  apply IsBigO.of_bound 1
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with x hx
  simpa only [Real.norm_eq_abs,abs_pow,one_mul] using
    pow_le_pow_of_le_one (abs_nonneg x) (abs_lt.mpr hx).le h

theorem cos_quartic :
    (fun x : ℝ => Real.cos x - (1-x^2/2+x^4/24)) =O[𝓝 0] (fun x => x^6) := by
  have ht := (taylor_isLittleO_univ (x₀ := 0) (n := 6) Real.contDiff_cos).isBigO
  have he (x : ℝ) : taylorWithinEval Real.cos 6 Set.univ 0 x =
      1-x^2/2+x^4/24-x^6/720 := by
    norm_num [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_univ, iteratedDeriv_succ, Real.deriv_cos,
      Real.deriv_sin, deriv.neg', Pi.neg_apply]
    <;> ring
  simp only [he,sub_zero] at ht
  exact (ht.add ((isBigO_refl (fun x : ℝ => x^6) (𝓝 0)).const_mul_left (-1/720))).congr_left
    (fun x => by ring)

theorem cos_quadratic :
    (fun x : ℝ => Real.cos x - (1-x^2/2)) =O[𝓝 0] (fun x => x^4) := by
  exact ((cos_quartic.trans (pow_isBigO (by omega : 4 ≤ 6))).add
    ((isBigO_refl (fun x : ℝ => x^4) (𝓝 0)).const_mul_left (1/24))).congr_left
      (fun x => by ring)

theorem one_sub_cos :
    (fun x : ℝ => 1-Real.cos x) =O[𝓝 0] (fun x => x^2) := by
  exact (((cos_quadratic.trans (pow_isBigO (by omega : 2 ≤ 4))).neg_left).add
    ((isBigO_refl (fun x : ℝ => x^2) (𝓝 0)).const_mul_left (1/2))).congr_left
      (fun x => by ring)

theorem log_quadratic :
    (fun x : ℝ => Real.log (1-x)+x+x^2/2) =O[𝓝 0] (fun x => x^3) := by
  apply IsBigO.of_bound 2
  filter_upwards [Ioo_mem_nhds (by norm_num : (-(1/2):ℝ)<0)
    (by norm_num : (0:ℝ)<1/2)] with x hx
  have ha : |x| < 1/2 := abs_lt.mpr hx
  have hd : 0 < 1-|x| := by linarith
  have h := Real.abs_log_sub_add_sum_range_le (by linarith : |x|<1) 2
  norm_num [Finset.sum_range_succ] at h
  calc
    ‖Real.log (1-x)+x+x^2/2‖ = |x+x^2/2+Real.log (1-x)| := by
      rw [Real.norm_eq_abs]; congr 1; ring
    _ ≤ |x|^3/(1-|x|) := h
    _ ≤ 2*|x|^3 := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3)
        (show 0 ≤ 1-2*|x| by linarith)]
    _ = 2*‖x^3‖ := by rw [Real.norm_eq_abs,abs_pow]

theorem log_cos_quartic :
    (fun x : ℝ => Real.log (Real.cos x)+x^2/2+x^4/12)
      =O[𝓝 0] (fun x => x^6) := by
  have ht : Tendsto (fun x : ℝ => 1-Real.cos x) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_cos.tendsto (0:ℝ)).const_sub 1
  have hl := (log_quadratic.comp_tendsto ht).trans (one_sub_cos.pow 3)
  have hsq := (cos_quadratic.neg_left).mul (one_sub_cos.add
    ((isBigO_refl (fun x : ℝ => x^2) (𝓝 0)).const_mul_left (1/2)))
  have hsq' : (fun x : ℝ => (1-Real.cos x)^2-x^4/4) =O[𝓝 0]
      (fun x => x^6) := hsq.congr (fun x => by ring) (fun x => by ring)
  have hl' : (fun x : ℝ => Real.log (Real.cos x)+(1-Real.cos x)+(1-Real.cos x)^2/2)
      =O[𝓝 0] (fun x => x^6) := by
    simpa only [Function.comp_def,sub_sub_cancel,← pow_mul] using hl
  exact ((hl'.add cos_quartic).sub (hsq'.const_mul_left (1/2))).congr_left
    (fun x => by ring)

theorem exp_quartic :
    (fun x : ℝ => Real.exp x-(1+x+x^2/2+x^3/6+x^4/24))
      =O[𝓝 0] (fun x => x^5) := by
  have h := Real.exp_sub_sum_range_isBigO_pow 5
  norm_num [Finset.sum_range_succ] at h
  exact h.congr_left (fun x => by ring)

end CF.P01.FourTermLocalTaylor
#print axioms CF.P01.FourTermLocalTaylor.log_cos_quartic
