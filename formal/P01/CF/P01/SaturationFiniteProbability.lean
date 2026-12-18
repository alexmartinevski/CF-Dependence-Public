import CF.P01.SaturationFiniteAll
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# P01 R72: realization of every finite saturated witness as a measure

The output of the geometric saturation recursion is a finite weighted
atomic witness. This module constructs its associated probability mass
function, transports it to a genuine probability measure on Fin n,
and shows exact agreement of complex marginal integrals.

The coefficients and atoms remain arbitrary: the argument is an exact
finite probability law construction, not a discrete numerical search.
-/

namespace CF.P01

open MeasureTheory

/-- Nonnegative finite weights summing to one give a genuine PMF. -/
noncomputable def SaturatedFiniteWitness.pmf
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    PMF (Fin A.n) := by
  have hSum :
      (∑ k : Fin A.n, ENNReal.ofReal (A.weight k)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => A.weight_nonneg k)]
    rw [A.weight_sum]
    norm_num
  exact PMF.ofFintype (fun k => ENNReal.ofReal (A.weight k)) hSum

/-- The probability distribution on the finite atom index type. -/
noncomputable def SaturatedFiniteWitness.probabilityMeasure
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    Measure (Fin A.n) :=
  A.pmf.toMeasure

/-- The total measure is exactly one. -/
theorem SaturatedFiniteWitness.probabilityMeasure_prob
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    IsProbabilityMeasure A.probabilityMeasure := by
  unfold SaturatedFiniteWitness.probabilityMeasure
  infer_instance

/-- Atomic masses, converted back to real coefficients, recover the
    original weights exactly. -/
theorem SaturatedFiniteWitness.pmf_toReal
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r)
    (k : Fin A.n) :
    (A.pmf k).toReal = A.weight k := by
  simp [SaturatedFiniteWitness.pmf,
    ENNReal.toReal_ofReal (A.weight_nonneg k)]

/-- The finite-witness real marginal means are exactly the
    Bochner integrals of the same atom coordinates. -/
theorem SaturatedFiniteWitness.probabilityMeasure_marginal
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r)
    (i : Fin d) :
    (∫ k, A.atom k i ∂A.probabilityMeasure) = (r i : ℂ) := by
  change (∫ k, A.atom k i ∂A.pmf.toMeasure) = (r i : ℂ)
  rw [PMF.integral_eq_sum]
  calc
    (∑ k : Fin A.n, (A.pmf k).toReal • A.atom k i) =
        (∑ k : Fin A.n, (A.weight k : ℂ) * A.atom k i) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [A.pmf_toReal k]
      exact Complex.real_smul
    _ = (r i : ℂ) := A.marginal i

/-- The joint product has the pointwise value -1, so its
    genuine probability expectation is also -1. -/
theorem SaturatedFiniteWitness.probabilityMeasure_joint
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    (∫ k, ∏ i : Fin d, A.atom k i ∂A.probabilityMeasure) =
      (-1 : ℂ) := by
  letI : IsProbabilityMeasure A.probabilityMeasure :=
    A.probabilityMeasure_prob
  have hFun :
      (fun k : Fin A.n => ∏ i : Fin d, A.atom k i) =
      (fun _ : Fin A.n => (-1 : ℂ)) := by
    funext k
    exact A.product_neg_one k
  rw [hFun]
  simp

end CF.P01

#print axioms CF.P01.SaturatedFiniteWitness.probabilityMeasure_prob
#print axioms CF.P01.SaturatedFiniteWitness.pmf_toReal
#print axioms CF.P01.SaturatedFiniteWitness.probabilityMeasure_marginal
#print axioms CF.P01.SaturatedFiniteWitness.probabilityMeasure_joint
