import CF.P01.BernoulliWitness

/-!
# FORM P01 R39: dimension-two Bernoulli attainment

Specializing the common-sign probability measure to two angles
gives the exact complex defect -sin(theta)*sin(phi).
When both sines are nonnegative its modulus is their product.
This proves the lower-bound (attainment) component in d=2; the
universal upper bound still needs the L² variance/CS bridge.
-/

namespace CF.P01

open MeasureTheory

/-- The two prescribed phase angles as a vector indexed by Fin 2. -/
def twoAngles (θ φ : ℝ) : Fin 2 → ℝ := ![θ, φ]

theorem twoAngles_sum (θ φ : ℝ) :
    (∑ j : Fin 2, twoAngles θ φ j) = θ + φ := by
  simp [twoAngles, Fin.sum_univ_two]

theorem twoAngles_cos_prod (θ φ : ℝ) :
    (∏ j : Fin 2, (Real.cos (twoAngles θ φ j) : ℂ)) =
      (Real.cos θ : ℂ) * (Real.cos φ : ℂ) := by
  simp [twoAngles, Fin.prod_univ_two]

/-- Exact complex defect of the joint two-point probability law. -/
theorem fairCoin_two_defect (θ φ : ℝ) :
    factorizationDefect fairCoin
      (fun j b => angularCommonSign (twoAngles θ φ) b j) =
      -((Real.sin θ * Real.sin φ : ℝ) : ℂ) := by
  rw [fairCoin_angular_defect, twoAngles_sum, twoAngles_cos_prod]
  have h := two_angle_cosine_deficit θ φ
  exact_mod_cast (by linarith : Real.cos (θ + φ) -
    Real.cos θ * Real.cos φ = -(Real.sin θ * Real.sin φ))

/-- The attained modulus is the nonnegative sine product. -/
theorem fairCoin_two_defect_norm (θ φ : ℝ)
    (hθ : 0 ≤ Real.sin θ) (hφ : 0 ≤ Real.sin φ) :
    ‖factorizationDefect fairCoin
      (fun j b => angularCommonSign (twoAngles θ φ) b j)‖ =
      Real.sin θ * Real.sin φ := by
  rw [fairCoin_two_defect, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg hθ hφ)

end CF.P01

#print axioms CF.P01.twoAngles_sum
#print axioms CF.P01.twoAngles_cos_prod
#print axioms CF.P01.fairCoin_two_defect
#print axioms CF.P01.fairCoin_two_defect_norm
