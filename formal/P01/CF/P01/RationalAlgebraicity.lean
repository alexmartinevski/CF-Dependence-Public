import CF.P01.RationalPolynomial
import CF.P01.RationalChebyshev
import Mathlib.RingTheory.Algebraic.Integral

/-!
# P01 A17: algebraicity of the full rational scalar branch

The witness for the divided-angle cosine is the exact nonzero polynomial
over the rationals obtained from the source's integer polynomial.  Every
subsequent algebraicity statement is a closure consequence of that witness
and the exact stationary Chebyshev formulas.
-/

namespace CF.P01.RationalParameter

open Polynomial
open Polynomial.Chebyshev

/-- Rational polynomial evaluation preserves algebraicity, in any commutative algebra. -/
theorem isAlgebraic_aeval {A : Type*} [CommRing A] [Algebra ℚ A] {x : A}
    (hx : IsAlgebraic ℚ x) (p : Polynomial ℚ) :
    IsAlgebraic ℚ (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [map_add] using hp.add hq
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (isAlgebraic_algebraMap a).mul (hx.pow n)

/-- The first-kind value at an algebraic real argument is algebraic. -/
theorem isAlgebraic_T_eval {x : ℝ} (hx : IsAlgebraic ℚ x) (n : ℤ) :
    IsAlgebraic ℚ ((T ℝ n).eval x) := by
  have hmap : T ℝ n = (T ℚ n).map (algebraMap ℚ ℝ) := by simp
  rw [hmap, Polynomial.eval_map_algebraMap]
  exact isAlgebraic_aeval hx _

/-- The second-kind value at an algebraic real argument is algebraic. -/
theorem isAlgebraic_U_eval {x : ℝ} (hx : IsAlgebraic ℚ x) (n : ℤ) :
    IsAlgebraic ℚ ((U ℝ n).eval x) := by
  have hmap : U ℝ n = (U ℚ n).map (algebraMap ℚ ℝ) := by simp
  rw [hmap, Polynomial.eval_map_algebraMap]
  exact isAlgebraic_aeval hx _

/-- The selected divided-angle cosine is a root of the exact real image. -/
theorem realPolynomial_eval_root {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    (realPolynomial r s).eval (rootCos r s) = 0 := by
  rw [realPolynomial_eval, T_denominator_eval hs, stationarity_power hs hrs, sub_self]

/-- The same root equation in the literal algebra-evaluation form over the rationals. -/
theorem rationalPolynomial_aeval_root {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    Polynomial.aeval (rootCos r s) (rationalPolynomial r s) = 0 := by
  rw [rationalPolynomial_aeval]
  exact realPolynomial_eval_root hs hrs

/-- Algebraicity uses the nonzero rational polynomial, without a monicity assumption. -/
theorem isAlgebraic_rootCos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    IsAlgebraic ℚ (rootCos r s) := by
  exact ⟨rationalPolynomial r s,
    rationalPolynomial_ne_zero hs (denominator_lt_numerator hs hrs),
    rationalPolynomial_aeval_root hs hrs⟩

/-- The cosine of the original critical angle is algebraic. -/
theorem isAlgebraic_criticalCos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    IsAlgebraic ℚ (criticalCos r s) := by
  rw [← T_denominator_eval hs]
  exact isAlgebraic_T_eval (isAlgebraic_rootCos hs hrs) _

/-- Both source denominator and numerator polynomial values are algebraic. -/
theorem isAlgebraic_U_at_root {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) (n : ℤ) :
    IsAlgebraic ℚ ((U ℝ n).eval (rootCos r s)) :=
  isAlgebraic_U_eval (isAlgebraic_rootCos hs hrs) n

/-- The exact rational formula proves algebraicity of the original real power. -/
theorem isAlgebraic_critical_rpow {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    IsAlgebraic ℚ (criticalCos r s ^ parameter r s) := by
  rw [critical_rpow_eq hs hrs, div_eq_mul_inv]
  exact ((isAlgebraic_criticalCos hs hrs).mul
    (isAlgebraic_U_at_root hs hrs ((r : ℤ) - 1))).mul
      (isAlgebraic_U_at_root hs hrs ((s : ℤ) - 1)).inv

/-- The sharp constant is algebraic for every rational parameter greater than two. -/
theorem isAlgebraic_constant {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    IsAlgebraic ℚ (ContinuousBranch.constant (parameter r s)) := by
  rw [constant_eq_chebyshev hs hrs, div_eq_mul_inv]
  exact (((isAlgebraic_T_eval (isAlgebraic_rootCos hs hrs) (s : ℤ)).mul
    (isAlgebraic_U_at_root hs hrs ((r : ℤ) - 1))).mul
      (isAlgebraic_U_at_root hs hrs ((s : ℤ) - 1)).inv).sub
        (isAlgebraic_T_eval (isAlgebraic_rootCos hs hrs) (r : ℤ))

/-- The sine is algebraic by its quadratic relation with the algebraic cosine. -/
theorem isAlgebraic_critical_sin {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    IsAlgebraic ℚ (Real.sin (ContinuousBranch.angle (parameter r s))) := by
  apply IsAlgebraic.of_pow (n := 2) (by norm_num)
  have he : Real.sin (ContinuousBranch.angle (parameter r s)) ^ 2 =
      1 - criticalCos r s ^ 2 := by
    dsimp [criticalCos]
    nlinarith [Real.sin_sq_add_cos_sq (ContinuousBranch.angle (parameter r s))]
  rw [he]
  exact isAlgebraic_one.sub ((isAlgebraic_criticalCos hs hrs).pow 2)

/-- The tangent needed in the derivative's logarithmic form is algebraic. -/
theorem isAlgebraic_critical_tan {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    IsAlgebraic ℚ (Real.tan (ContinuousBranch.angle (parameter r s))) := by
  rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  exact (isAlgebraic_critical_sin hs hrs).mul (isAlgebraic_criticalCos hs hrs).inv

end CF.P01.RationalParameter
