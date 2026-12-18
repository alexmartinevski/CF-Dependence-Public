import CF.P01.SaturationFiniteExtraction

/-!
# P01 R70: finite atomic parity witness at a cube vertex

The original P01 saturation argument starts from cube vertices having
at least two zero marginal means. R60 already produced a genuine
probability law with the required means, unit phases and product -1.
R69 identifies the law with a finite weighted atomic witness.

This module closes the exact conversion for every specified zero
coordinate set containing two distinct indices. No product-measure
independence is assumed of the OUTPUT complex coordinates, and no
finite-state search or numerical certificate appears.
-/

namespace CF.P01

open MeasureTheory

/-- Every 0/1 mean vector with at least two distinct zero coordinates
    has a finite atomic saturated unit-phase witness. -/
noncomputable def saturatedCubeFiniteWitness
    {d : ℕ} (zero : Fin d → Prop) [DecidablePred zero]
    (i0 i1 : Fin d) (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) :
    SaturatedFiniteWitness
      (fun i : Fin d => if zero i then (0 : ℝ) else 1) := by
  classical
  let Ω := {i : Fin d // zero i} → Bool
  let μ : Measure Ω := parityProbability (ι := {i : Fin d // zero i})
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ]
    unfold parityProbability
    infer_instance
  let W : Fin d → Ω → ℂ :=
    fun i b => cubeVertexCoupling zero i0 hi0 b i
  have hUnit : ∀ (i : Fin d) (b : Ω), ‖W i b‖ = 1 := by
    intro i b
    exact cubeVertexCoupling_norm_one zero i0 hi0 b i
  have hProduct : ∀ b : Ω, (∏ i : Fin d, W i b) = (-1 : ℂ) := by
    intro b
    exact cubeVertexCoupling_product_neg_one zero i0 hi0 b
  have hMean : ∀ i : Fin d,
      (∫ b, W i b ∂μ) =
        (((if zero i then (0 : ℝ) else 1) : ℝ) : ℂ) := by
    intro i
    change (∫ b : Ω, cubeVertexCoupling zero i0 hi0 b i
      ∂parityProbability) = _
    rw [cubeVertexCoupling_marginal zero i0 i1 hi0 hi1 hne i]
    split_ifs <;> norm_num
  exact finiteSaturatedWitnessOfProbability μ
    (fun i : Fin d => if zero i then (0 : ℝ) else 1)
    W hUnit hProduct hMean

/-- The exact cube-vertex existence statement consumed by the
    geometric saturation recursion once two zero indices are known. -/
theorem saturatedCubeFinite_of_two_zero_indices
    {d : ℕ} (zero : Fin d → Prop) [DecidablePred zero]
    (i0 i1 : Fin d) (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) :
    Nonempty (SaturatedFiniteWitness
      (fun i : Fin d => if zero i then (0 : ℝ) else 1)) :=
  ⟨saturatedCubeFiniteWitness zero i0 i1 hi0 hi1 hne⟩

end CF.P01

#print axioms CF.P01.saturatedCubeFinite_of_two_zero_indices
