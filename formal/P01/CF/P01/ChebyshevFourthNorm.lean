import CF.P01.ScalarQuartic

/-!
# P01 R80: global absolute fourth Chebyshev deviation

The source P01 cor:critical claims C_4=9/7 for the whole Chebyshev
norm on [-1,1]. R79 already gave the sharp upper bound for
  x^4 - cos(4 arccos x).
Here we supply the opposite sign and the actual polynomial
uniform-norm statement, with an explicit equality witness.

Only exact polynomial inequalities and natural coefficients enter.
-/

namespace CF.P01

/-- The fourth Chebyshev polynomial, with integer coefficients. -/
def fourthChebyshev (x : ℝ) : ℝ :=
  8 * x ^ 4 - 8 * x ^ 2 + 1

/-- Exact fourth-polynomial factorization gap. -/
theorem fourthChebyshev_sub_power (x : ℝ) :
    fourthChebyshev x - x ^ 4 = -quarticScalarGap x := by
  unfold fourthChebyshev quarticScalarGap
  ring

/-- The lower gap estimate uses only |x| <= 1. -/
theorem quarticScalarGap_ge_of_abs_le_one
    (x : ℝ) (hx : |x| ≤ 1) :
    -1 ≤ quarticScalarGap x := by
  have hx1 : -1 ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ 1 := (abs_le.mp hx).2
  have hprod : 0 ≤ (1 - x) * (1 + x) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : x ^ 2 ≤ 1 := by nlinarith [hprod]
  have hnonneg : 0 ≤ x ^ 2 * (8 - 7 * x ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  unfold quarticScalarGap
  nlinarith [hnonneg]

/-- The R79 sharp upper bound also bounds absolute value
    on the complete source interval [-1,1]. -/
theorem quarticScalarGap_abs_le_of_abs_le_one
    (x : ℝ) (hx : |x| ≤ 1) :
    |quarticScalarGap x| ≤ 9 / 7 := by
  have hlow := quarticScalarGap_ge_of_abs_le_one x hx
  have hupp := quarticScalarGap_le x
  exact abs_le.mpr ⟨by linarith, hupp⟩

/-- The full fourth Chebyshev uniform bound, rather than just
    the positive side of the scalar profile. -/
theorem fourthChebyshev_deviation_le
    (x : ℝ) (hx : |x| ≤ 1) :
    |fourthChebyshev x - x ^ 4| ≤ 9 / 7 := by
  rw [fourthChebyshev_sub_power, abs_neg]
  exact quarticScalarGap_abs_le_of_abs_le_one x hx

/-- The sharp fourth Chebyshev norm is actually attained inside [0,1]. -/
theorem fourthChebyshev_deviation_attainment :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      |fourthChebyshev x - x ^ 4| = 9 / 7 := by
  obtain ⟨x, hx0, hx1, hgap⟩ := quarticScalarGap_attainment
  refine ⟨x, hx0, hx1, ?_⟩
  rw [fourthChebyshev_sub_power, abs_neg, hgap]
  norm_num

/-- The source C_4=9/7 claim as an elementary universal
    bound and an attaining witness, without choosing a sup type. -/
theorem fourthChebyshev_norm_sharp :
    (∀ x : ℝ, |x| ≤ 1 →
      |fourthChebyshev x - x ^ 4| ≤ 9 / 7) ∧
    (∃ x : ℝ, |x| ≤ 1 ∧
      |fourthChebyshev x - x ^ 4| = 9 / 7) := by
  constructor
  · exact fourthChebyshev_deviation_le
  · obtain ⟨x, hx0, hx1, heq⟩ :=
      fourthChebyshev_deviation_attainment
    refine ⟨x, ?_, heq⟩
    exact abs_le.mpr ⟨by linarith, hx1⟩

end CF.P01

#print axioms CF.P01.fourthChebyshev_sub_power
#print axioms CF.P01.quarticScalarGap_ge_of_abs_le_one
#print axioms CF.P01.quarticScalarGap_abs_le_of_abs_le_one
#print axioms CF.P01.fourthChebyshev_deviation_le
#print axioms CF.P01.fourthChebyshev_deviation_attainment
#print axioms CF.P01.fourthChebyshev_norm_sharp
