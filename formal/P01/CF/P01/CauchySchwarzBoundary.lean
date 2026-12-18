import CF.P01.InductionSplit

/-!
# FORM P01 R36: sharp two-variable upper-bound ingredients

This module formalizes the universal unit-disk mean bound and the
Cauchy–Schwarz squared estimate in an arbitrary complex Hilbert space.
The latter will apply to the centered random variables after they
have been embedded in L². The L² identification and variance identity
remain explicit separate obligations.

No independence of random variables, finite-support enumeration,
numerical search, or new axioms enter this stage.
-/

namespace CF.P01

open MeasureTheory

/-- The expectation of a unit-disk-valued integrable random variable
    also lies in the unit disk. -/
theorem complex_mean_norm_le_one
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Integrable Z μ)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    ‖∫ ω, Z ω ∂μ‖ ≤ 1 := by
  calc
    ‖∫ ω, Z ω ∂μ‖ ≤ ∫ ω, ‖Z ω‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ (∫ _ω, (1 : ℝ) ∂μ) :=
      integral_mono_ae hZ.norm (integrable_const (1 : ℝ)) hBound
    _ = 1 := by simp

/-- Cauchy–Schwarz bounds the square of a complex covariance
    once its centered L² norms have the source variance bounds.
    This statement deliberately works in any complex Hilbert space. -/
theorem complex_cauchy_schwarz_squared
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (r s : ℝ)
    (hx : ‖x‖ ^ 2 ≤ 1 - r ^ 2)
    (hy : ‖y‖ ^ 2 ≤ 1 - s ^ 2) :
    ‖inner ℂ x y‖ ^ 2 ≤ (1 - r ^ 2) * (1 - s ^ 2) := by
  have hcs : ‖inner ℂ x y‖ ≤ ‖x‖ * ‖y‖ :=
    norm_inner_le_norm x y
  have hp : 0 ≤ ‖x‖ * ‖y‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsquare : ‖inner ℂ x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    have hn : 0 ≤ ‖inner ℂ x y‖ := norm_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hcs) (add_nonneg hp hn)]
  have ha : 0 ≤ 1 - r ^ 2 := (sq_nonneg (‖x‖)).trans hx
  have hprod : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤
      (1 - r ^ 2) * (1 - s ^ 2) :=
    mul_le_mul hx hy (sq_nonneg _) ha
  nlinarith [hsquare, hprod]

/-- The factorization defect for a single coordinate vanishes
    identically, without any integrability or probability assumptions. -/
theorem factorizationDefect_dim_one
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Fin 1 → Ω → ℂ) :
    factorizationDefect μ Z = 0 := by
  simp [factorizationDefect, Fin.prod_univ_succ]

end CF.P01

#print axioms CF.P01.complex_mean_norm_le_one
#print axioms CF.P01.complex_cauchy_schwarz_squared
#print axioms CF.P01.factorizationDefect_dim_one
