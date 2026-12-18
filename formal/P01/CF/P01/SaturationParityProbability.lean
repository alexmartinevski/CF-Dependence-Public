import CF.P01.SaturationParity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# FORM P01 R59 — independent fair signs and the all-zero cube vertex

Use the genuine finite product probability measure of independent fair
Boolean coordinates. The parity-coupled last sign from R58 also has
mean zero, provided at least one other fair coordinate exists.
All coordinates are unit-modulus and their product is -1 pointwise.

This is the exact all-zero-mean cube-vertex mechanism in source
P01, rather than a finite-state numerical calculation.
-/

namespace CF.P01

open MeasureTheory

/-- Independent fair Boolean coordinates indexed by any finite type. -/
noncomputable def parityProbability
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure (ι → Bool) :=
  Measure.pi (fun _ : ι => fairCoin)

/-- The ordinary sign has mean zero under the fair Bernoulli law. -/
theorem paritySign_integral_zero :
    (∫ b : Bool, paritySign b ∂fairCoin) = 0 := by
  rw [fairCoin_integral]
  norm_num [fairAverage, paritySign]

/-- The product of independent fair signs, with one distinguished
    factor replaced by 1, has mean zero when another index exists. -/
theorem parityAux_integral_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 i1 : ι) (hDistinct : i1 ≠ i0) :
    (∫ b : ι → Bool, parityAux i0 b ∂parityProbability) = 0 := by
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  have hProd :
      (∫ b : ι → Bool, parityAux i0 b ∂parityProbability) =
        ∏ i : ι,
          (∫ x : Bool, (if i = i0 then (1 : ℂ) else paritySign x)
            ∂fairCoin) := by
    unfold parityAux parityProbability
    exact integral_fintype_prod_eq_prod
      (f := fun i (x : Bool) =>
        if i = i0 then (1 : ℂ) else paritySign x)
      (μ := fun _ : ι => fairCoin)
  rw [hProd]
  apply Finset.prod_eq_zero (Finset.mem_univ i1)
  simp [hDistinct, paritySign_integral_zero]

/-- Every coordinate, including the parity-corrected final one, has
    zero mean, without any assumption of independent output signs. -/
theorem parityCoupling_integral_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 i1 : ι) (hDistinct : i1 ≠ i0) (i : ι) :
    (∫ b : ι → Bool, parityCoupling i0 b i ∂parityProbability) = 0 := by
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  by_cases h : i = i0
  · subst i
    simp only [parityCoupling, if_pos rfl, ite_true]
    rw [integral_neg, parityAux_integral_zero i0 i1 hDistinct]
    simp
  · have hEval :
        (∫ b : ι → Bool, paritySign (b i) ∂parityProbability) =
          (∫ x : Bool, paritySign x ∂fairCoin) := by
      unfold parityProbability
      exact integral_comp_eval (μ := fun _ : ι => fairCoin)
        (i := i) (f := paritySign) (by fun_prop)
    simp only [parityCoupling, if_neg h]
    rw [hEval, paritySign_integral_zero]

/-- An actual probability law with all zero marginal means, unit
    coordinate moduli and almost-sure product -1. -/
theorem all_zero_saturated_vertex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 i1 : ι) (hDistinct : i1 ≠ i0) :
    ∃ W : ι → (ι → Bool) → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂parityProbability) = (0 : ℂ)) ∧
      (∀ b, (∏ i : ι, W i b) = (-1 : ℂ)) := by
  refine ⟨(fun i b => parityCoupling i0 b i), ?_, ?_, ?_⟩
  · intro i b
    exact parityCoupling_norm_one i0 b i
  · intro i
    exact parityCoupling_integral_zero i0 i1 hDistinct i
  · intro b
    exact parityCoupling_product_neg_one i0 b

end CF.P01

#print axioms CF.P01.paritySign_integral_zero
#print axioms CF.P01.parityAux_integral_zero
#print axioms CF.P01.parityCoupling_integral_zero
#print axioms CF.P01.all_zero_saturated_vertex
