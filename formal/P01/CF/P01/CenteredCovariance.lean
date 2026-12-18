import CF.P01.CommonSign

/-!
# P01 R32: centered complex covariance identity

P01, proof of thm:profile, lines 130–149, starts by splitting the
factorization defect into a centered covariance and a lower-dimensional
remainder. This module proves the exact two-variable algebraic
probability identity on arbitrary probability spaces.

This is NOT yet the complex Cauchy–Schwarz upper bound or the sharp
prescribed-mean profile.
-/

namespace CF.P01

open MeasureTheory

/-- The two-coordinate factorization defect as an ordinary complex
    probability integral. No independence assumption is present. -/
noncomputable def pairDefect
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z W : Ω → ℂ) : ℂ :=
  (∫ ω, Z ω * W ω ∂μ) -
    (∫ ω, Z ω ∂μ) * (∫ ω, W ω ∂μ)

/-- Expanding two centered variables and integrating gives the
    product mean identity. Integrability is stated explicitly. -/
theorem integral_centered_product
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ)
    (hZ : Integrable Z μ) (hW : Integrable W μ)
    (hZW : Integrable (fun ω => Z ω * W ω) μ) :
    (∫ ω, (Z ω - (∫ u, Z u ∂μ)) *
      (W ω - (∫ u, W u ∂μ)) ∂μ) =
      (∫ ω, Z ω * W ω ∂μ) -
        (∫ ω, Z ω ∂μ) * (∫ ω, W ω ∂μ) := by
  let m : ℂ := ∫ ω, Z ω ∂μ
  let n : ℂ := ∫ ω, W ω ∂μ
  have hmW : Integrable (fun ω => m * W ω) μ := hW.const_mul m
  have hnZ : Integrable (fun ω => n * Z ω) μ := hZ.const_mul n
  calc
    (∫ ω, (Z ω - (∫ u, Z u ∂μ)) *
        (W ω - (∫ u, W u ∂μ)) ∂μ) =
      (∫ ω, Z ω * W ω - m * W ω - n * Z ω + m * n ∂μ) := by
        congr 1
        funext ω
        dsimp [m, n]
        ring
    _ = (∫ ω, Z ω * W ω ∂μ) - m * n := by
      have hAdd := integral_add ((hZW.sub hmW).sub hnZ)
        (integrable_const (m * n))
      have hSub := integral_sub (hZW.sub hmW) hnZ
      have hSub2 := integral_sub hZW hmW
      simp only [Pi.sub_apply, Pi.add_apply, integral_const] at hAdd hSub hSub2
      rw [hAdd, hSub, hSub2, integral_const_mul, integral_const_mul]
      have hMass : μ.real Set.univ = 1 := by simp
      rw [hMass]
      simp [m, n] <;> ring
    _ = (∫ ω, Z ω * W ω ∂μ) -
        (∫ ω, Z ω ∂μ) * (∫ ω, W ω ∂μ) := rfl

/-- The centered expectation is exactly the complex defect. -/
theorem pairDefect_eq_centered
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ)
    (hZ : Integrable Z μ) (hW : Integrable W μ)
    (hZW : Integrable (fun ω => Z ω * W ω) μ) :
    pairDefect μ Z W =
      ∫ ω, (Z ω - (∫ u, Z u ∂μ)) *
        (W ω - (∫ u, W u ∂μ)) ∂μ := by
  exact (integral_centered_product μ Z W hZ hW hZW).symm

end CF.P01

#print axioms CF.P01.integral_centered_product
#print axioms CF.P01.pairDefect_eq_centered
