import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# P01 A5: a signed sine-comparison kernel

The exact derivative is retained, not just a monotonicity conclusion.
No case distinction on the sign of cos (a*t) is required.
-/

namespace CF.P01

noncomputable def sineWronskian (a b t : ℝ) : ℝ :=
  a * (Real.sin (b * t) * Real.cos (a * t)) -
    b * (Real.cos (b * t) * Real.sin (a * t))

/-- Exact differential identity, valid without sign assumptions. -/
theorem hasDerivAt_sineWronskian (a b t : ℝ) :
    HasDerivAt (sineWronskian a b)
      (-(a ^ 2 - b ^ 2) * Real.sin (a * t) * Real.sin (b * t)) t := by
  have hsa := ((hasDerivAt_id t).const_mul a).sin
  have hca := ((hasDerivAt_id t).const_mul a).cos
  have hsb := ((hasDerivAt_id t).const_mul b).sin
  have hcb := ((hasDerivAt_id t).const_mul b).cos
  have h := ((hsb.mul hca).const_mul a).sub ((hcb.mul hsa).const_mul b)
  change HasDerivAt (sineWronskian a b) _ t at h
  apply h.congr_deriv
  dsimp
  ring

@[simp] theorem sineWronskian_zero (a b : ℝ) : sineWronskian a b 0 = 0 := by
  simp [sineWronskian]

/-- The kernel is negative on the full first positive-sine interval. -/
theorem sineWronskian_neg {a b t : ℝ}
    (hb : 0 < b) (hba : b < a) (ht : 0 < t) (htpi : t < Real.pi / a) :
    sineWronskian a b t < 0 := by
  have ha : 0 < a := lt_trans hb hba
  have hder : ∀ u ∈ Set.Ioo (0 : ℝ) t,
      -(a ^ 2 - b ^ 2) * Real.sin (a * u) * Real.sin (b * u) < 0 := by
    intro u hu
    have hau : a * u < Real.pi := by
      have h := (lt_div_iff₀ ha).mp (lt_trans hu.2 htpi)
      simpa [mul_comm] using h
    have hbu : b * u < Real.pi :=
      lt_trans (mul_lt_mul_of_pos_right hba hu.1) hau
    have hsa := Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hu.1) hau
    have hsb := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hu.1) hbu
    have hab : 0 < a ^ 2 - b ^ 2 := by nlinarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hab) hsa) hsb
  have hc : Continuous (sineWronskian a b) := by
    unfold sineWronskian
    fun_prop
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope
    (sineWronskian a b)
    (fun u => -(a ^ 2 - b ^ 2) * Real.sin (a * u) * Real.sin (b * u))
    ht hc.continuousOn (fun u _ => hasDerivAt_sineWronskian a b u)
  have hn : sineWronskian a b t / t < 0 := by
    have hneg := hder u hu
    rw [he] at hneg
    simpa only [sineWronskian_zero, sub_zero] using hneg
  simpa using (div_lt_iff₀ ht).mp hn

/-- Exact derivative of the sine ratio, at every nonzero denominator. -/
theorem hasDerivAt_sine_ratio (a b t : ℝ) (hb : Real.sin (b * t) ≠ 0) :
    HasDerivAt (fun u => Real.sin (a * u) / Real.sin (b * u))
      (sineWronskian a b t / Real.sin (b * t) ^ 2) t := by
  have h := (((hasDerivAt_id t).const_mul a).sin).div
    (((hasDerivAt_id t).const_mul b).sin) hb
  change HasDerivAt (fun u => Real.sin (a * u) / Real.sin (b * u)) _ t at h
  apply h.congr_deriv
  dsimp [sineWronskian]
  ring

/-- Strict decrease, with no restriction on the cosine signs. -/
theorem strictAntiOn_sine_ratio {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictAntiOn (fun t => Real.sin (a * t) / Real.sin (b * t))
      (Set.Ioo 0 (Real.pi / a)) := by
  have ha : 0 < a := lt_trans hb hba
  have hs : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / a), 0 < Real.sin (b * t) := by
    intro t ht
    have hat : a * t < Real.pi := by
      simpa [mul_comm] using (lt_div_iff₀ ha).mp ht.2
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hb ht.1)
      (lt_trans (mul_lt_mul_of_pos_right hba ht.1) hat)
  apply strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) (Real.pi / a))
  · intro t ht
    exact (hasDerivAt_sine_ratio a b t (hs t ht).ne').continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.pi / a) := by simpa using ht
    rw [(hasDerivAt_sine_ratio a b t (hs t ht').ne').deriv]
    exact div_neg_of_neg_of_pos (sineWronskian_neg hb hba ht'.1 ht'.2)
      (sq_pos_of_pos (hs t ht'))

/-- The original tan(x)/x comparison survives as a corollary of the kernel. -/
theorem tan_div_argument_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y < Real.pi / 2) : Real.tan x / x < Real.tan y / y := by
  have hypos : 0 < y := lt_trans hx hxy
  have ha : 1 < y / x := (lt_div_iff₀ hx).mpr (by simpa using hxy)
  have hax : x < Real.pi / (y / x) := by
    apply (lt_div_iff₀ (div_pos hypos hx)).mpr
    have he : x * (y / x) = y := by field_simp [hx.ne']
    rw [he]
    linarith [Real.pi_pos]
  have hw := sineWronskian_neg (a := y / x) (b := 1)
    (by norm_num) ha hx hax
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy⟩
  have he : y / x * x = y := div_mul_cancel₀ y hx.ne'
  simp only [sineWronskian, one_mul, he] at hw
  have hw' : y * Real.sin x * Real.cos y < x * Real.cos x * Real.sin y := by
    have hm := mul_lt_mul_of_pos_right (sub_neg.mp hw) hx
    have heleft : (y / x * (Real.sin x * Real.cos y)) * x =
        y * Real.sin x * Real.cos y := by
      calc
        _ = (y / x * x) * (Real.sin x * Real.cos y) := by ring
        _ = _ := by rw [he]; ring
    rw [heleft] at hm
    nlinarith [hm]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_div, div_div]
  apply (div_lt_div_iff₀ (mul_pos hcx hx) (mul_pos hcy hypos)).mpr
  nlinarith [hw']

end CF.P01
