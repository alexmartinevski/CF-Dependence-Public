import CF.P01.RealIntervalNormalization
import CF.P01.RealIntervalCube

/-!
# P01 A16: the retained probabilistic sign/parity chain

For a measurable finite family of real signs, N is the actual number of
negative coordinates and piEven is the probability that N is even.
The exact identities A = 2*piEven - 1 and E[N] >= 1-piEven retain the
scientific source's parity argument on an arbitrary probability space.
-/

open MeasureTheory Set

namespace CF.P01.RealInterval

theorem measurable_negativeCount
    {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω => negativeCount s (fun i => X i ω)) := by
  classical
  simp only [negativeCount, Finset.card_filter]
  exact s.measurable_sum (fun i hi =>
    Measurable.ite (measurableSet_eq_fun (hX i hi) measurable_const)
      measurable_const measurable_const)

theorem measurableSet_even_negativeCount
    {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Measurable (X i)) :
    MeasurableSet {ω | Even (negativeCount s (fun i => X i ω))} := by
  have hEven : MeasurableSet {n : ℕ | Even n} := MeasurableSet.of_discrete
  exact hEven.preimage (measurable_negativeCount s X hX)

/-- The actual negative count is integrable for every measurable finite
family under a finite measure, even before imposing the sign hypothesis. -/
theorem negativeCount_integrable
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Measurable (X i)) :
    Integrable (fun ω => (negativeCount s (fun i => X i ω) : ℝ)) μ := by
  have hm : Measurable (fun ω => (negativeCount s (fun i => X i ω) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_negativeCount s X hX)
  apply Integrable.of_bound hm.aestronglyMeasurable (s.card : ℝ)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast negativeCount_le_card s (fun i => X i ω)

theorem ae_abs_le_one_of_signs
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (X : ι → Ω → ℝ)
    (hS : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 1 ∨ X i ω = -1) :
    ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 := by
  intro i hi
  filter_upwards [hS] with ω hω
  rcases hω i hi with h | h <;> simp [h]

/-- The exact first moment of the actual count, with the source coefficient 1/2. -/
theorem integral_negativeCount_eq_half_sub_sum
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Measurable (X i))
    (hS : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 1 ∨ X i ω = -1) :
    (∫ ω, (negativeCount s (fun i => X i ω) : ℝ) ∂μ) =
      ((s.card : ℝ) - ∑ i ∈ s, (∫ ω, X i ω ∂μ)) / 2 := by
  have hB := ae_abs_le_one_of_signs μ s X hS
  have hi : ∀ i ∈ s, Integrable (X i) μ :=
    fun i hi => unitInterval_integrable μ (X i) (hX i hi) (hB i hi)
  have hs := integrable_finsetSum s hi
  have hpoint :
      (fun ω => (negativeCount s (fun i => X i ω) : ℝ)) =ᵐ[μ]
        (fun ω => ((s.card : ℝ) - ∑ i ∈ s, X i ω) / 2) := by
    filter_upwards [hS] with ω hω
    have h := sum_sign_eq_card_sub_two_negativeCount s (fun i => X i ω) hω
    linarith
  calc
    (∫ ω, (negativeCount s (fun i => X i ω) : ℝ) ∂μ) =
        ∫ ω, ((s.card : ℝ) - ∑ i ∈ s, X i ω) / 2 ∂μ :=
      integral_congr_ae hpoint
    _ = ((s.card : ℝ) - ∑ i ∈ s, (∫ ω, X i ω ∂μ)) / 2 := by
      rw [integral_div, integral_sub (integrable_const _) hs, integral_finsetSum s hi]
      simp

theorem integral_sign_product_eq_two_even_probability_sub_one
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Measurable (X i))
    (hS : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 1 ∨ X i ω = -1) :
    (∫ ω, ∏ i ∈ s, X i ω ∂μ) =
      2 * μ.real {ω | Even (negativeCount s (fun i => X i ω))} - 1 := by
  classical
  let E : Set Ω := {ω | Even (negativeCount s (fun i => X i ω))}
  have hE : MeasurableSet E := measurableSet_even_negativeCount s X hX
  have hpoint :
      (fun ω => ∏ i ∈ s, X i ω) =ᵐ[μ]
        (fun ω => 2 * E.indicator (fun _ : Ω => (1 : ℝ)) ω - 1) := by
    filter_upwards [hS] with ω hω
    simpa only [E, Set.indicator_apply, Set.mem_ofPred_eq] using
      sign_product_eq_two_even_sub_one s (fun i => X i ω) hω
  have hind : Integrable (E.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  calc
    (∫ ω, ∏ i ∈ s, X i ω ∂μ) =
        ∫ ω, 2 * E.indicator (fun _ : Ω => (1 : ℝ)) ω - 1 ∂μ :=
      integral_congr_ae hpoint
    _ = 2 * μ.real E - 1 := by
      rw [integral_sub (hind.const_mul 2) (integrable_const (1 : ℝ)),
        integral_const_mul, integral_indicator_const _ hE]
      simp

theorem integral_negativeCount_ge_one_sub_even_probability
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Measurable (X i))
    (hS : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 1 ∨ X i ω = -1) :
    1 - μ.real {ω | Even (negativeCount s (fun i => X i ω))} ≤
      ∫ ω, (negativeCount s (fun i => X i ω) : ℝ) ∂μ := by
  have hp : Integrable (fun ω => ∏ i ∈ s, X i ω) μ :=
    finite_real_product_integrable μ s X hX (ae_abs_le_one_of_signs μ s X hS)
  have hN := negativeCount_integrable μ s X hX
  have hpoint : ∀ᵐ ω ∂μ,
      1 - (∏ i ∈ s, X i ω) ≤ 2 * (negativeCount s (fun i => X i ω) : ℝ) := by
    filter_upwards [hS] with ω hω
    have h := one_sub_prod_le_sum s (fun i => X i ω) (by
      intro i hi
      rcases hω i hi with h | h <;> simp [h])
    rwa [sum_one_sub_sign_eq_two_negativeCount s (fun i => X i ω) hω] at h
  have hle := integral_mono_ae ((integrable_const (1 : ℝ)).sub hp)
    (hN.const_mul 2) hpoint
  change (∫ ω, (1 : ℝ) - ∏ i ∈ s, X i ω ∂μ) ≤
    ∫ ω, 2 * (negativeCount s (fun i => X i ω) : ℝ) ∂μ at hle
  rw [integral_sub (integrable_const (1 : ℝ)) hp, integral_const_mul,
    integral_sign_product_eq_two_even_probability_sub_one μ s X hX hS] at hle
  have hOne : (∫ _ω : Ω, (1 : ℝ) ∂μ) = 1 := by simp
  rw [hOne] at hle
  linarith

/-- The complete retained source parity chain for arbitrary finite real sign
families on an arbitrary probability space. -/
theorem sign_parity_expectation
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Measurable (X i))
    (hS : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 1 ∨ X i ω = -1) :
    (∫ ω, ∏ i ∈ s, X i ω ∂μ) =
      2 * μ.real {ω | Even (negativeCount s (fun i => X i ω))} - 1 ∧
    1 - μ.real {ω | Even (negativeCount s (fun i => X i ω))} ≤
      ∫ ω, (negativeCount s (fun i => X i ω) : ℝ) ∂μ :=
  ⟨integral_sign_product_eq_two_even_probability_sub_one μ s X hX hS,
    integral_negativeCount_ge_one_sub_even_probability μ s X hX hS⟩

end CF.P01.RealInterval

#print axioms CF.P01.RealInterval.negativeCount_integrable
#print axioms CF.P01.RealInterval.sign_parity_expectation
