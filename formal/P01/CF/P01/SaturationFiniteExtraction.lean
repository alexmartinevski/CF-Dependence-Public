import CF.P01.SaturationFiniteReduction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# FORM P01 R69: convert a finite probability coupling to finite atoms

A genuine probability distribution on a finite measurable space can be
enumerated as finitely many atoms. Their weights are probabilities of
singletons. The exact Bochner-integral formula for finite spaces
transfers its complex marginal means to weighted complex sums.

No uniformity or independence is required; this construction can be
applied to the parity product-space witness from P01 R60.
-/

namespace CF.P01

open MeasureTheory

/-- Any finite probability coupling with unit phases, constant product
    minus one and prescribed real marginal means yields a finite atomic
    witness in the sense of P01 R63. -/
noncomputable def finiteSaturatedWitnessOfProbability
    {d : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Fin d → ℝ) (W : Fin d → Ω → ℂ)
    (hUnit : ∀ i a, ‖W i a‖ = 1)
    (hProduct : ∀ a, (∏ i : Fin d, W i a) = (-1 : ℂ))
    (hMeans : ∀ i, (∫ a, W i a ∂μ) = (r i : ℂ)) :
    SaturatedFiniteWitness r := by
  classical
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let p : Fin (Fintype.card Ω) → ℝ :=
    fun k => μ.real {e k}
  let z : Fin (Fintype.card Ω) → Fin d → ℂ :=
    fun k i => W i (e k)
  have hInt (i : Fin d) : Integrable (W i) μ := by
    have hMeas : Measurable (W i) := measurable_of_finite _
    refine Integrable.of_bound hMeas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun a => le_of_eq (hUnit i a)
  have hMass : (∑ a : Ω, μ.real {a}) = 1 := by
    have hOne : (∫ _a : Ω, (1 : ℝ) ∂μ) =
        ∑ a : Ω, μ.real {a} • (1 : ℝ) :=
      integral_fintype (integrable_const (1 : ℝ))
    have hValue : (∫ _a : Ω, (1 : ℝ) ∂μ) = 1 := by simp
    rw [hValue] at hOne
    simpa only [smul_eq_mul, mul_one] using hOne.symm
  have hFormula (i : Fin d) :
      (∫ a, W i a ∂μ) =
      ∑ a : Ω, ((μ.real {a} : ℝ) : ℂ) * W i a := by
    rw [integral_fintype (hInt i)]
    simp only [Complex.real_smul]
  refine {
    n := Fintype.card Ω,
    weight := p,
    atom := z,
    weight_nonneg := ?_,
    weight_sum := ?_,
    unit_norm := ?_,
    product_neg_one := ?_,
    marginal := ?_
  }
  · intro k
    change 0 ≤ μ.real {e k}
    exact measureReal_nonneg
  · change (∑ k : Fin (Fintype.card Ω), μ.real {e k}) = 1
    calc
      (∑ k : Fin (Fintype.card Ω), μ.real {e k}) =
          (∑ a : Ω, μ.real {a}) := by
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 1 := hMass
  · intro k i
    exact hUnit i (e k)
  · intro k
    exact hProduct (e k)
  · intro i
    change (∑ k : Fin (Fintype.card Ω),
      ((μ.real {e k} : ℝ) : ℂ) * W i (e k)) = (r i : ℂ)
    calc
      (∑ k : Fin (Fintype.card Ω),
        ((μ.real {e k} : ℝ) : ℂ) * W i (e k)) =
          (∑ a : Ω, ((μ.real {a} : ℝ) : ℂ) * W i a) := by
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = (∫ a, W i a ∂μ) := (hFormula i).symm
      _ = (r i : ℂ) := hMeans i

end CF.P01

#print axioms CF.P01.finiteSaturatedWitnessOfProbability
