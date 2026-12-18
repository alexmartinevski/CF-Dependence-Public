import CF.P01.TwoAngleAttainment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# FORM P01 R40: d=2 exact prescribed-mean attainment

For arbitrary r,s in [0,1], choose theta=arccos r and phi=arccos s.
The genuine Bernoulli common-sign coupling has the two prescribed
complex first moments, unit-modulus coordinates, and exact defect
norm sqrt(1-r²)*sqrt(1-s²).

This closes the construction side of the source d=2 profile theorem.
It does not claim the universal upper bound.
-/

namespace CF.P01

open MeasureTheory

/-- The first Bernoulli marginal has exactly the required mean r. -/
theorem two_marginal_first
    (r s : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ b, angularCommonSign
      (twoAngles (Real.arccos r) (Real.arccos s)) b (0 : Fin 2) ∂fairCoin) =
      (r : ℂ) := by
  rw [fairCoin_angular_marginal]
  change (Real.cos (Real.arccos r) : ℂ) = _
  rw [Real.cos_arccos (by linarith) hr1]

/-- The second Bernoulli marginal has exactly the required mean s. -/
theorem two_marginal_second
    (r s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ b, angularCommonSign
      (twoAngles (Real.arccos r) (Real.arccos s)) b (1 : Fin 2) ∂fairCoin) =
      (s : ℂ) := by
  rw [fairCoin_angular_marginal]
  change (Real.cos (Real.arccos s) : ℂ) = _
  rw [Real.cos_arccos (by linarith) hs1]

/-- The exact attained defect norm for all r,s in the unit interval. -/
theorem two_prescribed_defect_norm
    (r s : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖factorizationDefect fairCoin
      (fun j b => angularCommonSign
        (twoAngles (Real.arccos r) (Real.arccos s)) b j)‖ =
      Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - s ^ 2) := by
  have hsinr : 0 ≤ Real.sin (Real.arccos r) := by
    rw [Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hsins : 0 ≤ Real.sin (Real.arccos s) := by
    rw [Real.sin_arccos]
    exact Real.sqrt_nonneg _
  rw [fairCoin_two_defect_norm _ _ hsinr hsins,
      Real.sin_arccos, Real.sin_arccos]

/-- One genuine two-atom coupling realizes all prescribed d=2
    marginal means, unit-modulus constraints, and the sharp
    lower-bound value simultaneously. -/
theorem exists_two_prescribed_witness
    (r s : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ Z : Fin 2 → Bool → ℂ,
      (∀ (j : Fin 2) (b : Bool), ‖Z j b‖ = 1) ∧
      (∫ b, Z (0 : Fin 2) b ∂fairCoin) = (r : ℂ) ∧
      (∫ b, Z (1 : Fin 2) b ∂fairCoin) = (s : ℂ) ∧
      ‖factorizationDefect fairCoin Z‖ =
        Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - s ^ 2) := by
  refine ⟨(fun j b => angularCommonSign
    (twoAngles (Real.arccos r) (Real.arccos s)) b j), ?_, ?_, ?_, ?_⟩
  · intro j b
    exact angularCommonSign_norm_one _ b j
  · exact two_marginal_first r s hr hr1
  · exact two_marginal_second r s hs hs1
  · exact two_prescribed_defect_norm r s hr hr1 hs hs1


end CF.P01

#print axioms CF.P01.two_marginal_first
#print axioms CF.P01.two_marginal_second
#print axioms CF.P01.two_prescribed_defect_norm
#print axioms CF.P01.exists_two_prescribed_witness
