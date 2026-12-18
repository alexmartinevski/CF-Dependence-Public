import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# P01 A15: the Gamma integral for a complex rate

The real shape is positive, including the singular range below one. Local
exponential domination proves holomorphic parameter dependence on the entire
right half-plane. The identity principle extends the accepted positive-real
rate Gamma integral to that half-plane.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace CF.P01.GammaDistance

noncomputable def laplaceIntegrand (α : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))

noncomputable def laplaceIntegral (α : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, laplaceIntegrand α z x

/-- The standard real Gamma domination, with an arbitrary positive rate. -/
theorem integrableOn_rpow_exp_decay {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-(b * x))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs zero_lt_one hb

theorem norm_laplaceIntegrand (α : ℝ) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖laplaceIntegrand α z x‖ = x ^ (α - 1) * Real.exp (-(z.re * x)) := by
  simp [laplaceIntegrand, Complex.norm_exp,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]

/-- The complex-rate integrand is integrable for every positive real shape. -/
theorem integrableOn_laplaceIntegrand {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 0 < z.re) : IntegrableOn (laplaceIntegrand α z) (Ioi 0) := by
  refine (integrableOn_rpow_exp_decay (s := α - 1) (by linarith) hz).mono' ?_ ?_
  · unfold laplaceIntegrand
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (norm_laplaceIntegrand α z hx.le).le

theorem hasDerivAt_laplaceIntegrand (α x : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => laplaceIntegrand α w x)
      (-(x : ℂ) * laplaceIntegrand α z x) z := by
  have h := ((((hasDerivAt_id z).mul_const (x : ℂ)).neg).cexp).const_mul
    (((x ^ (α - 1) : ℝ) : ℂ))
  apply h.congr_deriv
  dsimp [laplaceIntegrand]
  ring

theorem norm_laplaceIntegrand_deriv (α : ℝ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖-(x : ℂ) * laplaceIntegrand α z x‖ =
      x ^ α * Real.exp (-(z.re * x)) := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    norm_laplaceIntegrand α z hx.le, ← mul_assoc]
  have hpow : x * x ^ (α - 1) = x ^ α := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (α - 1)) := (Real.rpow_add hx _ _).symm
      _ = x ^ α := by congr 1; ring
  rw [hpow]

/-- Differentiation under the integral uses a positive half-rate neighborhood. -/
theorem differentiableAt_laplaceIntegral {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 0 < z.re) : DifferentiableAt ℂ (laplaceIntegral α) z := by
  let s : Set ℂ := {w | z.re / 2 < w.re}
  have hs : s ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show z.re / 2 < z.re by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := laplaceIntegrand α)
    (F' := fun w x => -(x : ℂ) * laplaceIntegrand α w x)
    (bound := fun x : ℝ => x ^ α * Real.exp (-(z.re / 2 * x))) hs
    (Filter.Eventually.of_forall fun w => by unfold laplaceIntegrand; fun_prop)
    (integrableOn_laplaceIntegrand hα hz)
    (by unfold laplaceIntegrand; fun_prop) ?_
    (integrableOn_rpow_exp_decay (by linarith) (by linarith : 0 < z.re / 2))
    (Filter.Eventually.of_forall fun x w _ => hasDerivAt_laplaceIntegrand α x w)
  · exact h.2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro w hw
    rw [norm_laplaceIntegrand_deriv α w hx]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le α)
    apply Real.exp_le_exp.mpr
    have hw' : z.re / 2 < w.re := hw
    exact neg_le_neg (mul_le_mul_of_nonneg_right hw'.le hx.le)

theorem analyticOnNhd_laplaceIntegral {α : ℝ} (hα : 0 < α) :
    AnalyticOnNhd ℂ (laplaceIntegral α) {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd
    (fun z hz => (differentiableAt_laplaceIntegral hα hz).differentiableWithinAt)
  exact isOpen_lt continuous_const Complex.continuous_re

theorem laplaceIntegral_ofReal {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    laplaceIntegral α (r : ℂ) = (Real.Gamma α : ℂ) * (r : ℂ) ^ (-(α : ℂ)) := by
  calc
    _ = ∫ x : ℝ in Ioi 0,
        (x : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-(r * x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp [laplaceIntegrand, Complex.ofReal_cpow hx.le, Complex.ofReal_sub]
    _ = (1 / (r : ℂ)) ^ (α : ℂ) * Complex.Gamma (α : ℂ) :=
      Complex.integral_cpow_mul_exp_neg_mul_Ioi (by simpa using hα) hr
    _ = _ := by
      rw [one_div, Complex.inv_cpow_ofReal_nonneg hr.le, ← Complex.cpow_neg,
        Complex.Gamma_ofReal, mul_comm]

/-- The Gamma Laplace integral for complex rates with positive real part. -/
theorem integral_rpow_mul_exp_neg_mul_complex {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 0 < z.re) :
    (∫ x : ℝ in Ioi 0,
      ((x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))) =
      (Real.Gamma α : ℂ) * z ^ (-(α : ℂ)) := by
  have hf := analyticOnNhd_laplaceIntegral hα
  have hg : AnalyticOnNhd ℂ
      (fun w : ℂ => (Real.Gamma α : ℂ) * w ^ (-(α : ℂ))) {w : ℂ | 0 < w.re} := by
    apply DifferentiableOn.analyticOnNhd
    · intro w hw
      exact ((differentiableAt_const _).mul
        (differentiableAt_id.cpow_const (Or.inl hw))).differentiableWithinAt
    · exact isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {w : ℂ | 0 < w.re} :=
    (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hreal : ∃ᶠ r : ℝ in 𝓝[≠] 1,
      laplaceIntegral α (r : ℂ) = (Real.Gamma α : ℂ) * (r : ℂ) ^ (-(α : ℂ)) := by
    have hpos0 : ∀ᶠ r : ℝ in 𝓝 1, 0 < r :=
      Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)
    have hpos : ∀ᶠ r : ℝ in 𝓝[≠] 1, 0 < r :=
      hpos0.filter_mono nhdsWithin_le_nhds
    exact hpos.frequently.mono fun r hr => laplaceIntegral_ofReal hα hr
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] 1,
      laplaceIntegral α w = (Real.Gamma α : ℂ) * w ^ (-(α : ℂ)) := by
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨xs, hxs, hxeq⟩ := hreal
    refine ⟨fun n => (xs n : ℂ), ?_, hxeq⟩
    rw [tendsto_nhdsWithin_iff] at hxs ⊢
    constructor
    · simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hxs.1
    · simpa using hxs.2
  exact (hf.eqOn_of_preconnected_of_frequently_eq hg hconv.isPreconnected
    (z₀ := 1) (by norm_num) hfreq) hz

#print axioms integral_rpow_mul_exp_neg_mul_complex

end CF.P01.GammaDistance
