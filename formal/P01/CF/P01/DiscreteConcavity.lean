import CF.P01.CurvatureInflection
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# P01 A10: strict discrete concavity of the sharp constants

For integer dimensions at least three, two applications of the mean value
theorem reduce the second difference to strict decrease of `C'` on `[3,∞)`.
The boundary dimension two is handled by the exact values `C₂,C₃,C₄` and the
natural comparison `48<49`.
-/

namespace CF.P01.Curvature

open Set
open CF.P01.ContinuousBranch

/-- The derivative of the real-parameter sharp constant is strictly decreasing
on the whole half-line where curvature is negative. -/
theorem strictAntiOn_constant_deriv_Ici_three :
    StrictAntiOn (deriv constant) (Set.Ici (3 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (3 : ℝ))
  · intro p hp
    have hp3le : (3 : ℝ) ≤ p := hp
    have hp2 : 2 < p := by linarith
    exact (hasDerivAt_constant_deriv hp2).continuousAt.continuousWithinAt
  · intro p hp
    have hp3 : 3 < p := by
      simpa only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] using hp
    exact constant_second_deriv_inflection_signs.2.2 p
      (lt_trans inflectionPoint_spec.1.2 hp3)

/-- Strict second-difference negativity for the real branch at every real
starting point `d>=3`. -/
theorem constant_second_difference_neg_real {d : ℝ} (hd : 3 ≤ d) :
    constant (d + 2) - 2 * constant (d + 1) + constant d < 0 := by
  have h01 : d < d + 1 := by linarith
  have h12 : d + 1 < d + 2 := by linarith
  have hcont1 : ContinuousOn constant (Set.Icc d (d + 1)) := by
    intro x hx
    exact (contDiffAt_constant (by linarith [hd, hx.1])).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn constant (Set.Icc (d + 1) (d + 2)) := by
    intro x hx
    exact (contDiffAt_constant (by linarith [hd, hx.1])).continuousAt.continuousWithinAt
  have hder1 : ∀ x ∈ Set.Ioo d (d + 1),
      HasDerivAt constant (deriv constant x) x := by
    intro x hx
    exact ((contDiffAt_constant (by linarith [hd, hx.1])).differentiableAt
      (by simp)).hasDerivAt
  have hder2 : ∀ x ∈ Set.Ioo (d + 1) (d + 2),
      HasDerivAt constant (deriv constant x) x := by
    intro x hx
    exact ((contDiffAt_constant (by linarith [hd, hx.1])).differentiableAt
      (by simp)).hasDerivAt
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_hasDerivAt_eq_slope constant
    (fun x => deriv constant x) h01 hcont1 hder1
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_hasDerivAt_eq_slope constant
    (fun x => deriv constant x) h12 hcont2 hder2
  have hξlt : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
  have hderiv : deriv constant ξ₂ < deriv constant ξ₁ :=
    strictAntiOn_constant_deriv_Ici_three
      (by exact le_trans hd hξ₁.1.le)
      (by exact le_trans hd (le_trans (by linarith) hξ₂.1.le))
      hξlt
  have heq₁' : deriv constant ξ₁ = constant (d + 1) - constant d := by
    rw [heq₁]
    ring
  have heq₂' : deriv constant ξ₂ = constant (d + 2) - constant (d + 1) := by
    rw [heq₂]
    ring
  rw [heq₁', heq₂'] at hderiv
  linarith

/-- Exact value of the real-parameter constant in dimension three. -/
theorem constant_three_eq_two_div_sqrt_three :
    constant 3 = 2 / Real.sqrt 3 := by
  let c := Real.cos (angle 3)
  let q := Real.sqrt 3
  have hp : (2 : ℝ) < 3 := by norm_num
  have hc : 0 < c := by dsimp [c]; exact branch_cos_pos hp
  have hc2 : c ^ 2 = 1 / 3 := by dsimp [c]; exact angle_three_cos_sq
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q ^ 2 = 3 := by dsimp [q]; exact Real.sq_sqrt (by norm_num)
  have hcq_sq : (c * q) ^ 2 = 1 := by
    rw [mul_pow, hc2, hq2]
    norm_num
  have hcq : c * q = 1 := by
    have hcq0 : 0 < c * q := mul_pos hc hq
    nlinarith
  have hcdiv : c = 1 / q := by
    apply (eq_div_iff hq.ne').2
    simpa [mul_comm] using hcq
  have hvalue : constant 3 = 3 * c * (1 - c ^ 2) := by
    rw [constant]
    have hv : value 3 (angle 3) = scalarAngleValue 3 (angle 3) := by
      simpa using value_natCast 3 (angle 3)
    rw [hv]
    dsimp [scalarAngleValue, c]
    rw [Real.cos_three_mul]
    ring
  rw [hvalue, hc2, hcdiv]
  ring

/-- The optimizer in dimension four has the exact cosine square `4/7`. -/
theorem angle_four_cos_sq : Real.cos (angle 4) ^ 2 = 4 / 7 := by
  let θ := angle 4
  let s := Real.sin θ
  let c := Real.cos θ
  have hp : (2 : ℝ) < 4 := by norm_num
  have hs : 0 < s := by dsimp [s, θ]; exact branch_sin_pos hp
  have hc : 0 < c := by dsimp [c, θ]; exact branch_cos_pos hp
  have hstat : Real.sin (4 * θ) = s * c ^ 3 := by
    have h := stationary_angle hp
    have hpow : Real.cos θ ^ ((4 : ℝ) - 1) = Real.cos θ ^ 3 := by
      norm_num [Real.rpow_natCast]
    dsimp [θ, s, c] at hpow ⊢
    simpa only [hpow] using h
  have hsin4 : Real.sin (4 * θ) = 4 * s * c * (2 * c ^ 2 - 1) := by
    calc
      Real.sin (4 * θ) = Real.sin (2 * (2 * θ)) := by ring
      _ = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := Real.sin_two_mul (2 * θ)
      _ = 4 * s * c * (2 * c ^ 2 - 1) := by
        dsimp [s, c]
        rw [Real.sin_two_mul, Real.cos_two_mul]
        ring
  have hfac : s * c * (7 * c ^ 2 - 4) = 0 := by
    rw [hsin4] at hstat
    nlinarith
  have hz : 7 * c ^ 2 - 4 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hs.ne' hc.ne')
  have hc2 : c ^ 2 = 4 / 7 := by nlinarith
  simpa [c, θ] using hc2

/-- Exact value of the real-parameter constant in dimension four. -/
theorem constant_four_eq_nine_sevenths : constant 4 = 9 / 7 := by
  calc
    constant 4 = scalarAngleValue 4 (angle 4) := by
      rw [constant]
      exact value_natCast 4 (angle 4)
    _ = quarticScalarGap (Real.cos (angle 4)) :=
      quartic_cosine_identity (angle 4)
    _ = 9 / 7 := quarticScalarGap_eq_of_sq _ angle_four_cos_sq

/-- The exceptional starting dimension has a strictly negative exact second
difference, reduced to `48<49`. -/
theorem constant_second_difference_two_neg :
    constant 4 - 2 * constant 3 + constant 2 < 0 := by
  have hq : 0 < Real.sqrt 3 := by positivity
  have hq2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad : 4 * Real.sqrt 3 < 7 := by
    by_contra hn
    have hle : 7 ≤ 4 * Real.sqrt 3 := le_of_not_gt hn
    nlinarith
  rw [constant_four_eq_nine_sevenths,
    constant_three_eq_two_div_sqrt_three, constant_two]
  have hcomp : (16 : ℝ) / 7 < 4 / Real.sqrt 3 := by
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7) hq).2
    nlinarith [hrad]
  calc
    (9 : ℝ) / 7 - 2 * (2 / Real.sqrt 3) + 1 =
        16 / 7 - 4 / Real.sqrt 3 := by ring
    _ < 0 := sub_neg.mpr hcomp

/-- Strict discrete concavity of the original integer sharp constants. -/
theorem sharpScalarConstant_second_difference_neg {d : ℕ} (hd : 2 ≤ d) :
    sharpScalarConstant (d + 2) - 2 * sharpScalarConstant (d + 1) +
      sharpScalarConstant d < 0 := by
  by_cases h2 : d = 2
  · subst d
    norm_num only [Nat.reduceAdd]
    rw [← constant_natCast (d := 4) (by norm_num),
      ← constant_natCast (d := 3) (by norm_num),
      ← constant_natCast (d := 2) (by norm_num)]
    exact constant_second_difference_two_neg
  · have hd3 : 3 ≤ d := by omega
    have hreal := constant_second_difference_neg_real
      (d := (d : ℝ)) (by exact_mod_cast hd3)
    rw [← constant_natCast (d := d + 2) (by omega),
      ← constant_natCast (d := d + 1) (by omega),
      ← constant_natCast (d := d) hd]
    norm_num [Nat.cast_add] at hreal ⊢
    exact hreal

end CF.P01.Curvature

#print axioms CF.P01.Curvature.constant_second_difference_neg_real
#print axioms CF.P01.Curvature.sharpScalarConstant_second_difference_neg
