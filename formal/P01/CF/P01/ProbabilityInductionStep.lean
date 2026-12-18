import CF.P01.AngleComplexBridge
import CF.P01.CovarianceUpper

/-!
# P01 R49 — the full probabilistic one-step unsaturated upper bound

Combines the genuine complex L² covariance inequality (R43),
the exact expectation split (R34), and the angular bound (R48).
The two random variables here can have arbitrary joint dependence.

This proves the source's induction step for W = product of previous
coordinates and Z = last coordinate, once the previous induction
hypothesis t <= R - cos(S) and the last mean cos(theta) are supplied.
No finite-state assumption, approximation, or optimization certificate.
-/

namespace CF.P01

open MeasureTheory

/-- One probabilistic induction step of P01 thm:profile, in the
    non-saturated regime. There is no independence hypothesis. -/
theorem profile_unsaturated_probability_step
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W Z : Ω → ℂ)
    (hW : Measurable W) (hZ : Measurable Z)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1)
    (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (R θ S : ℝ)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hθ0 : 0 ≤ θ) (hS0 : 0 ≤ S)
    (hθcos : 0 ≤ Real.cos θ)
    (hθS : θ + S ≤ Real.pi)
    (hMeanZ : (∫ ω, Z ω ∂μ) = (Real.cos θ : ℂ))
    (hPrevious :
      ‖(∫ ω, W ω ∂μ) - (R : ℂ)‖ ≤ R - Real.cos S) :
    ‖(∫ ω, W ω * Z ω ∂μ) -
        ((R * Real.cos θ : ℝ) : ℂ)‖ ≤
      R * Real.cos θ - Real.cos (θ + S) := by
  let u : ℂ := ∫ ω, W ω ∂μ
  let t : ℝ := ‖u - (R : ℂ)‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have hT : t ≤ R - Real.cos S := by
    simpa [t, u] using hPrevious
  have hIW : Integrable W μ := unitDisk_integrable μ W hW hBW
  have hIZ : Integrable Z μ := unitDisk_integrable μ Z hZ hBZ
  have hUW : ‖u‖ ≤ 1 := complex_mean_norm_le_one μ W hIW hBW
  have hUZ : ‖∫ ω, Z ω ∂μ‖ ≤ 1 :=
    complex_mean_norm_le_one μ Z hIZ hBZ
  have hU0 : 0 ≤ (1 : ℝ) - ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg u]
  have hV0 : 0 ≤ (1 : ℝ) - ‖∫ ω, Z ω ∂μ‖ ^ 2 := by
    nlinarith [norm_nonneg (∫ ω, Z ω ∂μ)]
  have hCovSq := complex_unitDisk_covariance_sq_le
    μ W Z hW hZ hBW hBZ
  have hCovRoot :
      ‖pairDefect μ W Z‖ ≤
        Real.sqrt (1 - ‖u‖ ^ 2) *
          Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) := by
    have hRootSq :
        (Real.sqrt (1 - ‖u‖ ^ 2) *
          Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2)) ^ 2 =
            (1 - ‖u‖ ^ 2) * (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hU0, Real.sq_sqrt hV0]
    have hProd : 0 ≤
        Real.sqrt (1 - ‖u‖ ^ 2) *
          Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    change ‖pairDefect μ W Z‖ ^ 2 ≤
      (1 - ‖u‖ ^ 2) * (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) at hCovSq
    nlinarith [norm_nonneg (pairDefect μ W Z), hRootSq]
  have hθπ : θ ≤ Real.pi := by linarith
  have hSin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hVnorm : ‖∫ ω, Z ω ∂μ‖ = Real.cos θ := by
    rw [hMeanZ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθcos]
  have hSinRoot :
      Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) = Real.sin θ := by
    rw [hVnorm]
    have hNonneg : 0 ≤ (1 : ℝ) - Real.cos θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    have hSqrtSq := Real.sq_sqrt hNonneg
    nlinarith [Real.sqrt_nonneg (1 - Real.cos θ ^ 2),
      Real.sin_sq_add_cos_sq θ]
  have hCov :
      ‖pairDefect μ W Z‖ ≤
        Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) := by
    rw [hSinRoot] at hCovRoot
    nlinarith [hCovRoot]
  have hSplit := last_coordinate_defect_bound
    μ W Z (R : ℂ) (Real.cos θ) hθcos hMeanZ
  have hAngle := profile_unsaturated_complex_angle_step
    u R t θ S hR0 hR1 ht0 hθ0 hS0 hθS hT rfl
  have hFinal :
      ‖(∫ ω, W ω * Z ω ∂μ) -
        (R : ℂ) * (Real.cos θ : ℂ)‖ ≤
        R * Real.cos θ - Real.cos (θ + S) := by
    calc
      ‖(∫ ω, W ω * Z ω ∂μ) -
        (R : ℂ) * (Real.cos θ : ℂ)‖ ≤
        ‖pairDefect μ W Z‖ + Real.cos θ * t := by
          simpa only [u, t] using hSplit
      _ ≤ Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
        Real.cos θ * t := by linarith only [hCov]
      _ ≤ R * Real.cos θ - Real.cos (θ + S) := hAngle
  simpa only [← Complex.ofReal_mul] using hFinal

end CF.P01

#print axioms CF.P01.profile_unsaturated_probability_step
