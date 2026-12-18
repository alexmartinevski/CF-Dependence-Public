import CF.P01.FiniteProductBound

/-!
# P01 R51 — exact non-saturated finite-dimensional upper bound

Induct on an arbitrary finite family of complex unit-disk random
variables. The angular mean constraints are
 E Z_i = cos(theta_i), theta_i >= 0, cos(theta_i) >= 0.
For total angle at most pi, the norm of the factorization defect
is bounded by product cos(theta_i) minus cos(sum theta_i).

At each step the previous product is measurable, integrable, and
unit-disk-valued by R50, while the probabilistic angle inequality
is exactly R49. No independence and no finite-state restriction.
-/

namespace CF.P01

open MeasureTheory

/-- A finite product of real numbers in [0,1] also lies in [0,1]. -/
theorem finite_product_real_unit_interval
    {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ 1 := by
  classical
  have hAll : ∀ u : Finset ι,
      (∀ i ∈ u, 0 ≤ f i ∧ f i ≤ 1) →
      (0 ≤ (∏ i ∈ u, f i) ∧ (∏ i ∈ u, f i) ≤ 1) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert a u hnot ih =>
        intro h
        have ha : 0 ≤ f a ∧ f a ≤ 1 :=
          h a (Finset.mem_insert_self a u)
        have hu : ∀ i ∈ u, 0 ≤ f i ∧ f i ≤ 1 :=
          fun i hi => h i (Finset.mem_insert_of_mem hi)
        have hSub := ih hu
        rw [Finset.prod_insert hnot]
        constructor
        · exact mul_nonneg ha.1 hSub.1
        · calc
            f a * (∏ i ∈ u, f i) ≤ (1 : ℝ) * 1 :=
              mul_le_mul ha.2 hSub.2 hSub.1 (by norm_num)
            _ = 1 := by norm_num
  exact hAll s hf

/-- General finite non-saturated upper bound with normalized complex
    marginal means. The joint coupling remains completely arbitrary. -/
theorem finite_profile_unsaturated_upper
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (Z : ι → Ω → ℂ) (θ : ι → ℝ)
    (hMeas : ∀ i ∈ s, Measurable (Z i))
    (hBound : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hAngle : ∀ i ∈ s, 0 ≤ θ i ∧ 0 ≤ Real.cos (θ i))
    (hMean : ∀ i ∈ s,
      (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ))
    (hTotal : (∑ i ∈ s, θ i) ≤ Real.pi) :
    ‖(∫ ω, ∏ i ∈ s, Z i ω ∂μ) -
      ((∏ i ∈ s, Real.cos (θ i) : ℝ) : ℂ)‖ ≤
        (∏ i ∈ s, Real.cos (θ i)) -
          Real.cos (∑ i ∈ s, θ i) := by
  classical
  have hAll : ∀ u : Finset ι,
      (∀ i ∈ u, Measurable (Z i)) →
      (∀ i ∈ u, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) →
      (∀ i ∈ u, 0 ≤ θ i ∧ 0 ≤ Real.cos (θ i)) →
      (∀ i ∈ u, (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ)) →
      ((∑ i ∈ u, θ i) ≤ Real.pi) →
      (‖(∫ ω, ∏ i ∈ u, Z i ω ∂μ) -
          ((∏ i ∈ u, Real.cos (θ i) : ℝ) : ℂ)‖ ≤
            (∏ i ∈ u, Real.cos (θ i)) -
              Real.cos (∑ i ∈ u, θ i)) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _ _ _ _ _
        simp
    | @insert a u hnot ih =>
        intro hm hb hθ hmean hsum
        have hmU : ∀ i ∈ u, Measurable (Z i) :=
          fun i hi => hm i (Finset.mem_insert_of_mem hi)
        have hbU : ∀ i ∈ u, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1 :=
          fun i hi => hb i (Finset.mem_insert_of_mem hi)
        have hθU : ∀ i ∈ u, 0 ≤ θ i ∧ 0 ≤ Real.cos (θ i) :=
          fun i hi => hθ i (Finset.mem_insert_of_mem hi)
        have hmeanU : ∀ i ∈ u,
            (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ) :=
          fun i hi => hmean i (Finset.mem_insert_of_mem hi)
        have hθa : 0 ≤ θ a ∧ 0 ≤ Real.cos (θ a) :=
          hθ a (Finset.mem_insert_self a u)
        have hmeanA :
            (∫ ω, Z a ω ∂μ) = (Real.cos (θ a) : ℂ) :=
          hmean a (Finset.mem_insert_self a u)
        let R : ℝ := ∏ i ∈ u, Real.cos (θ i)
        let S : ℝ := ∑ i ∈ u, θ i
        let W : Ω → ℂ := fun ω => ∏ i ∈ u, Z i ω
        have hS0 : 0 ≤ S := by
          dsimp [S]
          exact Finset.sum_nonneg (fun i hi => (hθU i hi).1)
        have hSbound : S ≤ Real.pi := by
          dsimp [S]
          have hSum : (∑ i ∈ insert a u, θ i) =
              θ a + ∑ i ∈ u, θ i := Finset.sum_insert hnot
          rw [hSum] at hsum
          linarith [hθa.1]
        have hθS : θ a + S ≤ Real.pi := by
          simpa only [S, Finset.sum_insert hnot] using hsum
        have hRU : 0 ≤ R ∧ R ≤ 1 := by
          exact finite_product_real_unit_interval u
            (fun i => Real.cos (θ i))
            (fun i hi => ⟨(hθU i hi).2, Real.cos_le_one _⟩)
        have hW : Measurable W :=
          measurable_finite_complex_product u Z hmU
        have hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1 :=
          finite_complex_product_unitDisk μ u Z hbU
        have hPrev :
            ‖(∫ ω, W ω ∂μ) - (R : ℂ)‖ ≤
              R - Real.cos S := by
          simpa only [W, R, S] using
            (ih hmU hbU hθU hmeanU hSbound)
        have hStep := profile_unsaturated_probability_step
          μ W (Z a) hW (hm a (Finset.mem_insert_self a u))
          hBW (hb a (Finset.mem_insert_self a u))
          R (θ a) S hRU.1 hRU.2 hθa.1 hS0 hθa.2 hθS
          hmeanA hPrev
        simpa [W, R, S, Finset.prod_insert hnot,
          Finset.sum_insert hnot, mul_comm] using hStep
  exact hAll s hMeas hBound hAngle hMean hTotal

end CF.P01

#print axioms CF.P01.finite_product_real_unit_interval
#print axioms CF.P01.finite_profile_unsaturated_upper
