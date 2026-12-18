import CF.P01.ChebyshevBridge
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# FORM P01 R93: full-interval Chebyshev gap symmetry

The absolute deviation of T_d(x) from x^d is invariant under x -> -x,
for all natural dimensions and both parities.
-/

namespace CF.P01

theorem chebyshev_gap_abs_neg (d : ℕ) (x : ℝ) :
    |(-x) ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (-x)| =
      |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| := by
  rw [Polynomial.Chebyshev.T_eval_neg]
  have hsign : (((d : ℤ).negOnePow : ℝ)) = (-1 : ℝ) ^ d := by
    exact Int.cast_negOnePow_natCast ℝ d
  rw [hsign, neg_pow]
  rw [← mul_sub, abs_mul]
  simp

end CF.P01

#print axioms CF.P01.chebyshev_gap_abs_neg
