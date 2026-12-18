import CF.P01.GlobalProfile

/-!
# P01 R79 — exact quartic scalar profile, with natural coefficients

The P01 critical-polynomial corollary reports the sharp scalar
constant C_4 = 9/7. This file proves its trigonometric scalar
optimization analytically and identifies an attaining angle.
The universal comparison across unequal prescribed mean moduli is
a separate paper-level reduction and is not asserted here.

The key identity is
  9/7 - (-7*x^4 + 8*x^2 - 1) = (7*x^2-4)^2/7.
-/

namespace CF.P01

/-- The fourth-angle scalar profile expressed in a real cosine coordinate. -/
def quarticScalarGap (x : ℝ) : ℝ :=
  -7 * x ^ 4 + 8 * x ^ 2 - 1

/-- The quartic Chebyshev-type identity for every real angle. -/
theorem quartic_cosine_identity (θ : ℝ) :
    Real.cos θ ^ 4 - Real.cos (4 * θ) =
      quarticScalarGap (Real.cos θ) := by
  have h4 : Real.cos (4 * θ) =
      2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
    calc
      Real.cos (4 * θ) = Real.cos (2 * (2 * θ)) := by ring
      _ = 2 * Real.cos (2 * θ) ^ 2 - 1 :=
        Real.cos_two_mul (2 * θ)
      _ = 2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
        rw [Real.cos_two_mul θ]
  rw [h4]
  unfold quarticScalarGap
  ring

/-- Sharp global quartic scalar bound, with no restriction on x. -/
theorem quarticScalarGap_le (x : ℝ) :
    quarticScalarGap x ≤ 9 / 7 := by
  have hsq : 0 ≤ (7 * x ^ 2 - 4) ^ 2 := sq_nonneg _
  unfold quarticScalarGap
  nlinarith [hsq]

/-- Equality is attained at every x with x²=4/7. -/
theorem quarticScalarGap_eq_of_sq (x : ℝ)
    (hx : x ^ 2 = 4 / 7) :
    quarticScalarGap x = 9 / 7 := by
  unfold quarticScalarGap
  have hx4 : x ^ 4 = (4 / 7 : ℝ) ^ 2 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (4 / 7 : ℝ) ^ 2 := by rw [hx]
  rw [hx4, hx]
  norm_num

/-- The elementary profile formula has the exact sharp value 9/7
    at a concrete point in the unit interval. -/
theorem quarticScalarGap_attainment :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      quarticScalarGap x = 9 / 7 := by
  let x : ℝ := Real.sqrt (4 / 7)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 4 / 7 := Real.sq_sqrt (by norm_num)
  have hx1 : x ≤ 1 := by
    nlinarith [hx2]
  exact ⟨x, hx0, hx1, quarticScalarGap_eq_of_sq x hx2⟩

/-- All angles satisfy the sharp fourth-angle scalar upper bound. -/
theorem quartic_angle_bound (θ : ℝ) :
    Real.cos θ ^ 4 - Real.cos (4 * θ) ≤ 9 / 7 := by
  rw [quartic_cosine_identity]
  exact quarticScalarGap_le (Real.cos θ)

/-- The bound is attained by an angle in the first quadrant. -/
theorem quartic_angle_attainment :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      Real.cos θ ^ 4 - Real.cos (4 * θ) = 9 / 7 := by
  let c : ℝ := Real.sqrt (4 / 7)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 4 / 7 := Real.sq_sqrt (by norm_num)
  have hc1 : c ≤ 1 := by nlinarith [hc2]
  refine ⟨Real.arccos c, Real.arccos_nonneg _, ?_, ?_⟩
  · exact Real.arccos_le_pi_div_two.mpr hc0
  · rw [quartic_cosine_identity, Real.cos_arccos (by linarith) hc1]
    exact quarticScalarGap_eq_of_sq c hc2

end CF.P01

#print axioms CF.P01.quartic_cosine_identity
#print axioms CF.P01.quarticScalarGap_le
#print axioms CF.P01.quarticScalarGap_eq_of_sq
#print axioms CF.P01.quarticScalarGap_attainment
#print axioms CF.P01.quartic_angle_bound
#print axioms CF.P01.quartic_angle_attainment
