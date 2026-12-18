import CF.P01.SaturationParityProbability

/-!
# P01 R60 — arbitrary saturated 0/1 cube vertices

Take any finite set of coordinates whose prescribed mean is zero,
with at least two such coordinates. All remaining means are one.
The probability space is the finite product of independent fair
Boolean signs indexed by the zero coordinates. On the zero subset,
use the parity coupling from R59; on its complement, set the
coordinate identically one.

The resulting means are exactly 0/1, all coordinate moduli equal
one and the entire product is identically -1. This is the second
base case of P01's saturated convex splitting.
-/

namespace CF.P01

open MeasureTheory

/-- Extend the parity coupling on the zero-mean coordinate subtype
    by constant one on all other coordinates. -/
noncomputable def cubeVertexCoupling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 : ι) (hi0 : zero i0)
    (b : {i : ι // zero i} → Bool) (i : ι) : ℂ :=
  if hi : zero i then
    parityCoupling (⟨i0, hi0⟩ : {i : ι // zero i}) b ⟨i, hi⟩
  else 1

/-- Every coordinate stays on the complex unit circle. -/
theorem cubeVertexCoupling_norm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 : ι) (hi0 : zero i0)
    (b : {i : ι // zero i} → Bool) (i : ι) :
    ‖cubeVertexCoupling zero i0 hi0 b i‖ = 1 := by
  by_cases hi : zero i
  · simp only [cubeVertexCoupling, dif_pos hi]
    exact parityCoupling_norm_one ⟨i0, hi0⟩ b ⟨i, hi⟩
  · simp [cubeVertexCoupling, hi]

/-- Source P01 cube-vertex parity product is -1 POINTWISE. -/
theorem cubeVertexCoupling_product_neg_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 : ι) (hi0 : zero i0)
    (b : {i : ι // zero i} → Bool) :
    (∏ i : ι, cubeVertexCoupling zero i0 hi0 b i) = (-1 : ℂ) := by
  classical
  unfold cubeVertexCoupling
  rw [Fintype.prod_dite]
  simpa using
    (parityCoupling_product_neg_one (⟨i0, hi0⟩ :
      {i : ι // zero i}) b)

/-- The cube-vertex marginals are exactly zero on the chosen
    subset and exactly one off it, with real probability integration. -/
theorem cubeVertexCoupling_marginal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 i1 : ι)
    (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) (i : ι) :
    (∫ b : {i : ι // zero i} → Bool,
      cubeVertexCoupling zero i0 hi0 b i ∂parityProbability) =
      if zero i then (0 : ℂ) else 1 := by
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  haveI : IsProbabilityMeasure
      (parityProbability (ι := {i : ι // zero i})) := by
    unfold parityProbability
    infer_instance
  have hne' : (⟨i1, hi1⟩ : {i : ι // zero i}) ≠
      (⟨i0, hi0⟩ : {i : ι // zero i}) := by
    intro h
    exact hne (congrArg Subtype.val h)
  by_cases hi : zero i
  · simp only [cubeVertexCoupling, dif_pos hi, if_pos hi]
    exact parityCoupling_integral_zero
      (⟨i0, hi0⟩ : {i : ι // zero i})
      (⟨i1, hi1⟩ : {i : ι // zero i}) hne' ⟨i, hi⟩
  · simp [cubeVertexCoupling, hi]

/-- Every cube vertex with two or more zero coordinates has a
    genuine parity-based saturated coupling, not just an algebraic
    vector of target marginal means. -/
theorem saturated_cube_vertex_witness
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 i1 : ι) (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) :
    ∃ W : ι → ({i : ι // zero i} → Bool) → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂parityProbability) =
        if zero i then (0 : ℂ) else 1) ∧
      (∀ b, (∏ i : ι, W i b) = (-1 : ℂ)) := by
  refine ⟨(fun i b => cubeVertexCoupling zero i0 hi0 b i), ?_, ?_, ?_⟩
  · intro i b
    exact cubeVertexCoupling_norm_one zero i0 hi0 b i
  · intro i
    exact cubeVertexCoupling_marginal zero i0 i1 hi0 hi1 hne i
  · intro b
    exact cubeVertexCoupling_product_neg_one zero i0 hi0 b

end CF.P01

#print axioms CF.P01.cubeVertexCoupling_norm_one
#print axioms CF.P01.cubeVertexCoupling_product_neg_one
#print axioms CF.P01.cubeVertexCoupling_marginal
#print axioms CF.P01.saturated_cube_vertex_witness
