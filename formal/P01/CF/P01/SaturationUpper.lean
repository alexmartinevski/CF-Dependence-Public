import CF.P01.FiniteProfileUnsaturated

/-!
# P01 R52 — universal upper bound in the saturated regime

Every measurable unit-disk coupling, with arbitrary dependence, obeys
  norm( E product Z_i - product E Z_i )
    <= 1 + product norm(E Z_i).
For angle sum >= pi, this is precisely the required R+1 upper
bound of P01 thm:profile. The separate saturated attainability
problem is NOT inferred from this inequality.
-/

namespace CF.P01

open MeasureTheory

/-- Universal triangle upper bound for any finite dependent unit-disk
    family on a probability space. -/
theorem finite_profile_saturated_upper
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (Z : ι → Ω → ℂ)
    (hMeas : ∀ i ∈ s, Measurable (Z i))
    (hB : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖(∫ ω, ∏ i ∈ s, Z i ω ∂μ) -
        (∏ i ∈ s, (∫ ω, Z i ω ∂μ))‖ ≤
      1 + ∏ i ∈ s, ‖∫ ω, Z i ω ∂μ‖ := by
  have hProd :
      ‖∫ ω, ∏ i ∈ s, Z i ω ∂μ‖ ≤ 1 :=
    finite_complex_product_mean_norm_le_one μ s Z hMeas hB
  calc
    ‖(∫ ω, ∏ i ∈ s, Z i ω ∂μ) -
        (∏ i ∈ s, (∫ ω, Z i ω ∂μ))‖ ≤
      ‖∫ ω, ∏ i ∈ s, Z i ω ∂μ‖ +
        ‖∏ i ∈ s, (∫ ω, Z i ω ∂μ)‖ :=
      norm_sub_le _ _
    _ ≤ 1 + ∏ i ∈ s, ‖∫ ω, Z i ω ∂μ‖ := by
      rw [norm_prod]
      linarith only [hProd]

/-- The same inequality for the P01 factorization defect indexed by Fin d. -/
theorem profile_saturated_triangle_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i : Fin d, Measurable (Z i))
    (hB : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖factorizationDefect μ Z‖ ≤
      1 + ∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖ := by
  unfold factorizationDefect
  exact finite_profile_saturated_upper μ Finset.univ Z
    (fun i _ => hMeas i) (fun i _ => hB i)

end CF.P01

#print axioms CF.P01.finite_profile_saturated_upper
#print axioms CF.P01.profile_saturated_triangle_bound
