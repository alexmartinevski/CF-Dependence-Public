import CF.P01.TrigonometricWitness
import Mathlib.Probability.Distributions.Bernoulli

/-!
# FORM P01 R37 — the common fair sign as a genuine probability measure

The previous `fairAverage` was only an arithmetic two-point mean.
Here it becomes an actual Bochner integral over the uniform Bernoulli
measure on Bool. Thus the cosine-marginal and cosine-product identities
are true probability expectations, not just finite algebraic formulas.

Source: P01 `thm:profile`, unsaturated equality witness.
This is not a proof of the global profile upper bound.
-/

namespace CF.P01

open MeasureTheory ProbabilityTheory

/-- The equal-mass Bernoulli measure on two possible common signs. -/
noncomputable def fairCoin : Measure Bool :=
  bernoulliMeasure true false
    (⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ : unitInterval)

/-- The expectation is precisely the arithmetic mean of two states. -/
theorem fairCoin_integral (f : Bool → ℂ) :
    (∫ b, f b ∂fairCoin) = fairAverage f := by
  unfold fairCoin
  rw [integral_bernoulliMeasure]
  simp only [fairAverage]
  norm_num [Complex.real_smul]
  ring

/-- Mean of each unit-modulus coordinate under one shared fair sign. -/
theorem fairCoin_angular_marginal {d : ℕ}
    (θ : Fin d → ℝ) (j : Fin d) :
    (∫ b, angularCommonSign θ b j ∂fairCoin) =
      (Real.cos (θ j) : ℂ) := by
  rw [fairCoin_integral]
  exact angularCommonSign_marginal θ j

/-- The expectation of the entire product is cos of the angle sum. -/
theorem fairCoin_angular_joint {d : ℕ}
    (θ : Fin d → ℝ) :
    (∫ b, ∏ j : Fin d, angularCommonSign θ b j ∂fairCoin) =
      (Real.cos (∑ j : Fin d, θ j) : ℂ) := by
  rw [fairCoin_integral]
  exact angularCommonSign_joint θ

/-- Exact complex factorization defect of the common-sign coupling,
    now using probability integration rather than `fairAverage`. -/
theorem fairCoin_angular_defect {d : ℕ}
    (θ : Fin d → ℝ) :
    factorizationDefect fairCoin (fun j b => angularCommonSign θ b j) =
      (Real.cos (∑ j : Fin d, θ j) : ℂ) -
        ∏ j : Fin d, (Real.cos (θ j) : ℂ) := by
  unfold factorizationDefect
  rw [fairCoin_angular_joint]
  simp_rw [fairCoin_angular_marginal]

end CF.P01

#print axioms CF.P01.fairCoin_integral
#print axioms CF.P01.fairCoin_angular_marginal
#print axioms CF.P01.fairCoin_angular_joint
#print axioms CF.P01.fairCoin_angular_defect
