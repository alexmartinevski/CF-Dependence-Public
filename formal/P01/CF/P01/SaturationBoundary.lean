import CF.P01.UnsaturatedProfileSharp

/-!
# FORM P01 R56 — exact product-minus-one boundary witness

When the total angle sum equals pi, the existing common fair-sign
coupling realizes every cosine marginal and its product is -1
POINTWISE (not merely in expectation). This is the source P01
saturation boundary case and the base of convex splitting.

No finite exhaustive computation or additional kernel principle.
-/

namespace CF.P01

open MeasureTheory

/-- Positive pi corresponds to the phase -1 on the circle. -/
theorem angularPhase_pi :
    angularPhase Real.pi = (-1 : ℂ) := by
  simpa [angularPhase] using (Complex.exp_pi_mul_I)

/-- Negating an angle inverts its complex phase. -/
theorem angularPhase_neg (θ : ℝ) :
    angularPhase (-θ) = (angularPhase θ)⁻¹ := by
  unfold angularPhase
  have h : (((-θ : ℝ) : ℂ) * Complex.I) =
      -(((θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg]

theorem angularPhase_neg_pi :
    angularPhase (-Real.pi) = (-1 : ℂ) := by
  rw [angularPhase_neg, angularPhase_pi]
  norm_num

/-- The common fair-sign product is -1 in *both* states when
    the total angle is exactly pi. -/
theorem angularCommonSign_product_neg_one
    {d : ℕ} (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi)
    (b : Bool) :
    (∏ i : Fin d, angularCommonSign θ b i) = (-1 : ℂ) := by
  cases b with
  | false =>
      change (∏ i : Fin d, angularPhase (-θ i)) = (-1 : ℂ)
      rw [angularPhase_prod, Finset.sum_neg_distrib, hSum]
      exact angularPhase_neg_pi
  | true =>
      change (∏ i : Fin d, angularPhase (θ i)) = (-1 : ℂ)
      rw [angularPhase_prod, hSum]
      exact angularPhase_pi

/-- Analytic source boundary realization as a genuine
    probability-space coupling on Bool, not an arithmetic proxy. -/
theorem saturated_boundary_witness
    {d : ℕ} (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi) :
    ∃ W : Fin d → Bool → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂fairCoin) =
        (Real.cos (θ i) : ℂ)) ∧
      (∀ b, (∏ i : Fin d, W i b) = (-1 : ℂ)) := by
  refine ⟨(fun i b => angularCommonSign θ b i), ?_, ?_, ?_⟩
  · intro i b
    exact angularCommonSign_norm_one θ b i
  · intro i
    exact fairCoin_angular_marginal θ i
  · intro b
    exact angularCommonSign_product_neg_one θ hSum b

end CF.P01

#print axioms CF.P01.angularPhase_pi
#print axioms CF.P01.angularPhase_neg
#print axioms CF.P01.angularPhase_neg_pi
#print axioms CF.P01.angularCommonSign_product_neg_one
#print axioms CF.P01.saturated_boundary_witness
