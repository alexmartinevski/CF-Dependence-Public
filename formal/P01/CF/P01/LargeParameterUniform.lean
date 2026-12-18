import CF.P01.LargeParameterDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Asymptotics.Defs

/-!
# P01 A13: uniform large-parameter angular curvature

An explicit analytic estimate holds throughout the closed trial interval.
Consequently it applies to every moving intermediate point, with no continuity
or differentiability hypothesis on the choice of that point.
-/

namespace CF.P01.LargeParameter

open Set Filter Asymptotics
open CF.P01.ContinuousBranch

theorem cos_pos_on_trial_interval {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc (alpha p) (Real.pi / p)) : 0 < Real.cos t :=
  cos_pos_on_domain hp ⟨le_trans (alpha_pos hp).le ht.1, ht.2⟩

theorem phase_mem_trial_interval {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc (alpha p) (Real.pi / p)) :
    Real.pi - p * t ∈ Icc 0 (alpha p) := by
  have hp0 : 0 < p := by linarith
  have hu := (le_div_iff₀ hp0).mp ht.2
  have hl := mul_le_mul_of_nonneg_left ht.1 hp0.le
  have he := mul_alpha_eq_pi_sub (p := p) (by linarith)
  constructor <;> linarith

/-- A finite uniform bound for the second angular derivative of the original
objective. The real exponent is kept throughout. -/
theorem uniform_second_derivative_bound {p t : ℝ} (hp : 4 ≤ p)
    (ht : t ∈ Icc (alpha p) (Real.pi / p)) :
    |p * deriv (equation p) t + p ^ 2| ≤ p + 3 * Real.pi ^ 2 / 2 := by
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 ≤ p - 1 := by linarith
  have hpm2 : 0 ≤ p - 2 := by linarith
  have ht0 : 0 ≤ t := le_trans (alpha_pos hp2).le ht.1
  have hc : 0 < Real.cos t := cos_pos_on_trial_interval hp2 ht
  let δ := Real.pi - p * t
  have hδ : δ ∈ Icc 0 (alpha p) := phase_mem_trial_interval hp2 ht
  have hδu : p * δ ≤ Real.pi := by
    simpa only [mul_comm] using
      (le_div_iff₀ hp0).mp (le_trans hδ.2 (alpha_lt_upper hp2).le)
  have htu : p * t ≤ Real.pi := by
    simpa only [mul_comm] using (le_div_iff₀ hp0).mp ht.2
  have hδsq : p ^ 2 * δ ^ 2 ≤ Real.pi ^ 2 := by
    simpa only [mul_pow] using
      (pow_le_pow_left₀ (mul_nonneg hp0.le hδ.1) hδu 2)
  have htsq : p ^ 2 * t ^ 2 ≤ Real.pi ^ 2 := by
    simpa only [mul_pow] using
      (pow_le_pow_left₀ (mul_nonneg hp0.le ht0) htu 2)
  have hssq : p ^ 2 * Real.sin t ^ 2 ≤ Real.pi ^ 2 := by
    exact (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (sq_nonneg p)).trans htsq
  have hr1pos : 0 ≤ Real.cos t ^ (p - 1) := (Real.rpow_pos_of_pos hc _).le
  have hr2pos : 0 ≤ Real.cos t ^ (p - 2) := (Real.rpow_pos_of_pos hc _).le
  have hr1 : Real.cos t ^ (p - 1) ≤ 1 :=
    Real.rpow_le_one hc.le (Real.cos_le_one t) hpm1
  have hr2 : Real.cos t ^ (p - 2) ≤ 1 :=
    Real.rpow_le_one hc.le (Real.cos_le_one t) hpm2
  have hA0 : 0 ≤ p ^ 2 * (1 - Real.cos δ) :=
    mul_nonneg (sq_nonneg p) (sub_nonneg.mpr (Real.cos_le_one δ))
  have hA : p ^ 2 * (1 - Real.cos δ) ≤ Real.pi ^ 2 / 2 := by
    have hgap : 1 - Real.cos δ ≤ δ ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]
    have hm := mul_le_mul_of_nonneg_left hgap (sq_nonneg p)
    nlinarith
  have hB0 : 0 ≤ p * (Real.cos t * Real.cos t ^ (p - 1)) :=
    mul_nonneg hp0.le (mul_nonneg hc.le hr1pos)
  have hB : p * (Real.cos t * Real.cos t ^ (p - 1)) ≤ p := by
    have hinner : Real.cos t * Real.cos t ^ (p - 1) ≤ 1 := by
      calc
        Real.cos t * Real.cos t ^ (p - 1) ≤ Real.cos t * 1 :=
          mul_le_mul_of_nonneg_left hr1 hc.le
        _ ≤ 1 := by simpa only [mul_one] using Real.cos_le_one t
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hinner hp0.le
  have hC0 : 0 ≤ p * (p - 1) * Real.sin t ^ 2 * Real.cos t ^ (p - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp0.le hpm1) (sq_nonneg _)) hr2pos
  have hC : p * (p - 1) * Real.sin t ^ 2 * Real.cos t ^ (p - 2) ≤
      Real.pi ^ 2 := by
    calc
      p * (p - 1) * Real.sin t ^ 2 * Real.cos t ^ (p - 2) ≤
          p * (p - 1) * Real.sin t ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hr2
          (mul_nonneg (mul_nonneg hp0.le hpm1) (sq_nonneg _))
      _ ≤ p ^ 2 * Real.sin t ^ 2 := by
        have hcoeff : p * (p - 1) ≤ p ^ 2 := by nlinarith
        simpa only [mul_one] using mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ ≤ Real.pi ^ 2 := hssq
  have hphase : Real.cos (p * t) = -Real.cos δ := by
    dsimp [δ]
    rw [Real.cos_pi_sub]
    ring
  have hdecomp : p * deriv (equation p) t + p ^ 2 =
      p ^ 2 * (1 - Real.cos δ) -
        p * (Real.cos t * Real.cos t ^ (p - 1)) +
        p * (p - 1) * Real.sin t ^ 2 * Real.cos t ^ (p - 2) := by
    rw [(hasDerivAt_equation p t hc).deriv, hphase]
    ring
  rw [hdecomp]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg Real.pi]

/-- A uniform nondegeneracy bound valid beyond an explicit natural threshold. -/
theorem equation_deriv_le_neg_half_of_large {p t : ℝ}
    (hp : 4 + 3 * Real.pi ^ 2 ≤ p)
    (ht : t ∈ Icc (alpha p) (Real.pi / p)) :
    deriv (equation p) t ≤ -p / 2 := by
  have hp4 : 4 ≤ p := by nlinarith [sq_nonneg Real.pi]
  have hp0 : 0 < p := by linarith
  have hb := (abs_le.mp (uniform_second_derivative_bound hp4 ht)).2
  have hquad : 2 * p + 3 * Real.pi ^ 2 ≤ p ^ 2 := by
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp4), sq_nonneg Real.pi]
  have hscaled : p * deriv (equation p) t ≤ p * (-p / 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hscaled hp0

/-- Uniform curvature for an arbitrary moving intermediate point. -/
theorem second_derivative_remainder_isBigO {τ : ℝ → ℝ}
    (hτ : ∀ᶠ p in atTop, τ p ∈ Icc (alpha p) (Real.pi / p)) :
    (fun p => p * deriv (equation p) (τ p) + p ^ 2) =O[atTop]
      (fun p => p) := by
  apply IsBigO.of_bound (1 + 3 * Real.pi ^ 2 / 2)
  filter_upwards [hτ, eventually_ge_atTop (4 : ℝ)] with p ht hp
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hbound := uniform_second_derivative_bound hp ht
  have hscale := mul_le_mul_of_nonneg_left hp1
    (show 0 ≤ 3 * Real.pi ^ 2 / 2 by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0]
  nlinarith

/-- The interval is of inverse-parameter size even for a discontinuous choice. -/
theorem trial_interval_isBigO_inv {τ : ℝ → ℝ}
    (hτ : ∀ᶠ p in atTop, τ p ∈ Icc (alpha p) (Real.pi / p)) :
    τ =O[atTop] (fun p => 1 / p) := by
  apply IsBigO.of_bound Real.pi
  filter_upwards [hτ, eventually_ge_atTop (4 : ℝ)] with p ht hp
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ τ p := le_trans (alpha_pos hp2).le ht.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
    abs_of_pos (one_div_pos.mpr hp0)]
  simpa only [div_eq_mul_inv, one_mul] using ht.2

theorem trial_phase_isBigO_inv {τ : ℝ → ℝ}
    (hτ : ∀ᶠ p in atTop, τ p ∈ Icc (alpha p) (Real.pi / p)) :
    (fun p => Real.pi - p * τ p) =O[atTop] (fun p => 1 / p) := by
  apply IsBigO.of_bound Real.pi
  filter_upwards [hτ, eventually_ge_atTop (4 : ℝ)] with p ht hp
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hphase := phase_mem_trial_interval hp2 ht
  have hu := hphase.2.trans (alpha_lt_upper hp2).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hphase.1,
    abs_of_pos (one_div_pos.mpr hp0)]
  simpa only [div_eq_mul_inv, one_mul] using hu

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.uniform_second_derivative_bound
#print axioms CF.P01.LargeParameter.second_derivative_remainder_isBigO
