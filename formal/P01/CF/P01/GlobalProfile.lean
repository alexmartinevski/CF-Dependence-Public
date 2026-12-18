import CF.P01.UnsaturatedProfileSharp
import CF.P01.SaturationProfileSharp

/-!
# P01 R75: the global prescribed-mean profile in all finite dimensions

The original P01 theorem has two genuinely different attainment
models: one common fair sign when the total angle is at most pi,
and a finite atomic probability measure with product -1 in the
saturated region. The unified formula is R-cos(min(S,pi)).
Both upper bounds are universal over arbitrary dependent couplings.

This is the combined source theorem in universal-upper-bound and
attaining-witness form; source-equivalence review is still separate.
-/

namespace CF.P01

open MeasureTheory

/-- Exact P01 sharp profile as a function of the prescribed moduli. -/
noncomputable def prescribedMeanProfile {d : ℕ}
    (r : Fin d → ℝ) : ℝ :=
  (∏ i : Fin d, r i) -
    Real.cos (min (∑ i : Fin d, Real.arccos (r i)) Real.pi)

/-- The source formula in the region before angular saturation. -/
theorem prescribedMeanProfile_unsaturated {d : ℕ}
    (r : Fin d → ℝ)
    (hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    prescribedMeanProfile r =
      (∏ i : Fin d, r i) -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  simp only [prescribedMeanProfile, min_eq_left hS]

/-- The same source formula after saturation at total angle pi. -/
theorem prescribedMeanProfile_saturated {d : ℕ}
    (r : Fin d → ℝ)
    (hS : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    prescribedMeanProfile r = 1 + ∏ i : Fin d, r i := by
  simp only [prescribedMeanProfile, min_eq_right hS, Real.cos_pi]
  ring

/-- Uniform sharp upper bound in all finite dimensions, including
    arbitrary dependence, complex phases and both angle regimes. -/
theorem profile_global_prescribed_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i) :
    ‖factorizationDefect μ Z‖ ≤ prescribedMeanProfile r := by
  by_cases hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi
  · rw [prescribedMeanProfile_unsaturated r hS]
    exact profile_unsaturated_prescribed_upper μ Z r hMeas hUnit hMean hS
  · have hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) :=
      le_of_not_ge hS
    have hBound := profile_saturated_triangle_bound μ Z hMeas hUnit
    have hProd :
        (∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖) =
          ∏ i : Fin d, r i := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hMean i
    rw [hProd] at hBound
    rw [prescribedMeanProfile_saturated r hSat]
    exact hBound

/-- Attainment may use either a fair Bernoulli coupling (below pi)
    or a finite atomic measure (at and above pi). -/
def ProfileAttainable {d : ℕ} (r : Fin d → ℝ) : Prop :=
  ((∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi ∧
    ∃ W : Fin d → Bool → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂fairCoin) = (r i : ℂ)) ∧
      ‖factorizationDefect fairCoin W‖ = prescribedMeanProfile r) ∨
  (Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) ∧
    ∃ n : ℕ, ∃ ν : Measure (Fin n), ∃ W : Fin d → Fin n → ℂ,
      IsProbabilityMeasure ν ∧
      (∀ i k, ‖W i k‖ = 1) ∧
      (∀ k, (∏ i : Fin d, W i k) = (-1 : ℂ)) ∧
      (∀ i, (∫ k, W i k ∂ν) = (r i : ℂ)) ∧
      ‖factorizationDefect ν W‖ = prescribedMeanProfile r)

/-- There is a genuine attaining probability coupling at every
    admissible prescribed vector, with no numerical construction. -/
theorem profile_global_prescribed_attainment
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ProfileAttainable r := by
  by_cases hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi
  · left
    refine ⟨hS, ?_⟩
    obtain ⟨W, hUnit, hMean, hDef⟩ :=
      profile_unsaturated_prescribed_witness r hr hS
    refine ⟨W, hUnit, hMean, ?_⟩
    rw [prescribedMeanProfile_unsaturated r hS]
    exact hDef
  · right
    have hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) :=
      le_of_not_ge hS
    refine ⟨hSat, ?_⟩
    obtain ⟨A⟩ := saturatedFinite_all_means r hr hSat
    refine ⟨A.n, A.probabilityMeasure, (fun i k => A.atom k i),
      A.probabilityMeasure_prob, ?_, ?_, ?_, ?_⟩
    · intro i k
      exact A.unit_norm k i
    · intro k
      exact A.product_neg_one k
    · intro i
      exact A.probabilityMeasure_marginal i
    · rw [prescribedMeanProfile_saturated r hSat]
      exact A.probabilityMeasure_defect_norm (fun i => (hr i).1)

/-- Source P01 prescribed-mean theorem: every admissible coupling
    satisfies the displayed exact universal upper bound, and
    at least one actual probability coupling attains it. -/
theorem profile_global_prescribed_sharp
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i) :
    (‖factorizationDefect μ Z‖ ≤ prescribedMeanProfile r) ∧
      ProfileAttainable r := by
  exact ⟨profile_global_prescribed_upper μ Z r hMeas hUnit hMean,
    profile_global_prescribed_attainment r hr⟩

end CF.P01

#print axioms CF.P01.prescribedMeanProfile_unsaturated
#print axioms CF.P01.prescribedMeanProfile_saturated
#print axioms CF.P01.profile_global_prescribed_upper
#print axioms CF.P01.profile_global_prescribed_attainment
#print axioms CF.P01.profile_global_prescribed_sharp
