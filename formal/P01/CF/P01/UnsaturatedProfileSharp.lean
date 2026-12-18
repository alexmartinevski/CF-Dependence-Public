import CF.P01.UnsaturatedGeneralUpper

/-!
# P01 R55 — source-level sharp profile in the non-saturated region

For arbitrary d and prescribed real mean moduli r_i in [0,1]
with sum arccos(r_i) <= pi, the universal upper bound holds for
every joint coupling of measurable complex unit-disk coordinates.
An explicit common-sign Bernoulli coupling attains the exact
value. These are the two halves of the original P01 thm:profile
before the saturated region and the convex splitting argument.
-/

namespace CF.P01

open MeasureTheory

/-- Sharp universal P01 upper bound with prescribed mean moduli
    in the full non-saturated region, no independence assumption. -/
theorem profile_unsaturated_prescribed_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hMeas : ∀ i : Fin d, Measurable (Z i))
    (hB : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i : Fin d, ‖∫ ω, Z i ω ∂μ‖ = r i)
    (hSum : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    ‖factorizationDefect μ Z‖ ≤
      (∏ i : Fin d, r i) -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  have hTotal :
      (∑ i : Fin d, Real.arccos ‖∫ ω, Z i ω ∂μ‖) ≤ Real.pi := by
    simpa only [hMean] using hSum
  have h := profile_unsaturated_general_upper μ Z hMeas hB hTotal
  simpa only [hMean] using h

/-- Exact attainment in the complete non-saturated region,
    by a genuine common-sign probability measure on Bool. -/
theorem profile_unsaturated_prescribed_witness
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i : Fin d, 0 ≤ r i ∧ r i ≤ 1)
    (hSum : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    ∃ W : Fin d → Bool → ℂ,
      (∀ (i : Fin d) (b : Bool), ‖W i b‖ = 1) ∧
      (∀ i : Fin d, (∫ b, W i b ∂fairCoin) = (r i : ℂ)) ∧
      ‖factorizationDefect fairCoin W‖ =
        (∏ i : Fin d, r i) -
          Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  let θ : Fin d → ℝ := fun i => Real.arccos (r i)
  have hθ0 : ∀ i : Fin d, 0 ≤ θ i :=
    fun i => Real.arccos_nonneg _
  have hCos : ∀ i : Fin d, Real.cos (θ i) = r i := by
    intro i
    exact Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  have hCos0 : ∀ i : Fin d, 0 ≤ Real.cos (θ i) := by
    intro i
    rw [hCos i]
    exact (hr i).1
  have hSumθ : (∑ i : Fin d, θ i) ≤ Real.pi := hSum
  refine ⟨(fun i b => angularCommonSign θ b i), ?_, ?_, ?_⟩
  · intro i b
    exact angularCommonSign_norm_one θ b i
  · intro i
    rw [fairCoin_angular_marginal]
    exact congrArg (fun x : ℝ => (x : ℂ)) (hCos i)
  · have hAtt := common_sign_profile_attained θ hθ0 hCos0 hSumθ
    simp_rw [hCos] at hAtt
    exact hAtt

end CF.P01

#print axioms CF.P01.profile_unsaturated_prescribed_upper
#print axioms CF.P01.profile_unsaturated_prescribed_witness
