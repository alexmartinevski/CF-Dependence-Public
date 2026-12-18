import CF.P01.ScalarMaximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# FORM P01 R90 — canonical Chebyshev bridge in every integer degree

This connects the universal scalar objective to the canonical first-kind
Chebyshev polynomial. It does not assert the global absolute norm or
classify all maximizers.
-/

namespace CF.P01

/-- Pointwise scalar-to-Chebyshev identity for arbitrary integer dimension. -/
theorem scalarAngleValue_eq_chebyshev_gap (d : ℕ) (θ : ℝ) :
    scalarAngleValue d θ =
      Real.cos θ ^ d -
        (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ) := by
  simp [scalarAngleValue, Polynomial.Chebyshev.T_real_cos]

/-- The inverse cosine gives the exact same gap on [-1,1]. -/
theorem chebyshev_gap_eq_scalar_arccos (d : ℕ) (x : ℝ)
    (hx : -1 ≤ x ∧ x ≤ 1) :
    x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x =
      scalarAngleValue d (Real.arccos x) := by
  have hcos : Real.cos (Real.arccos x) = x :=
    Real.cos_arccos hx.1 hx.2
  simpa only [hcos] using
    (scalarAngleValue_eq_chebyshev_gap d (Real.arccos x)).symm

end CF.P01

#print axioms CF.P01.scalarAngleValue_eq_chebyshev_gap
#print axioms CF.P01.chebyshev_gap_eq_scalar_arccos
