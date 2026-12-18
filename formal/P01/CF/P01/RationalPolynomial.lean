import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# P01 A17: the nonzero rational-parameter Chebyshev polynomial

The source polynomial is constructed over the integers, with natural powers.
Its rational and real versions are canonical coefficient maps.  Evaluation
at one proves nonvanishing without estimating or isolating any roots.
-/

namespace CF.P01.RationalParameter

open Polynomial

/-- The exact integer polynomial for the parameter `r / s`. -/
noncomputable def integerPolynomial (r s : ℕ) : Polynomial ℤ :=
  Polynomial.Chebyshev.U ℤ ((r : ℤ) - 1) ^ s -
    Polynomial.Chebyshev.U ℤ ((s : ℤ) - 1) ^ s *
      Polynomial.Chebyshev.T ℤ (s : ℤ) ^ (r - s)

/-- The rational image used by the literal `IsAlgebraic ℚ` witness. -/
noncomputable def rationalPolynomial (r s : ℕ) : Polynomial ℚ :=
  (integerPolynomial r s).map (Int.castRingHom ℚ)

/-- The real image evaluated at the divided-angle cosine. -/
noncomputable def realPolynomial (r s : ℕ) : Polynomial ℝ :=
  (integerPolynomial r s).map (Int.castRingHom ℝ)

/-- Coefficient maps preserve the source's canonical Chebyshev expression. -/
theorem integerPolynomial_map {R : Type*} [CommRing R] (r s : ℕ) :
    (integerPolynomial r s).map (Int.castRingHom R) =
      Polynomial.Chebyshev.U R ((r : ℤ) - 1) ^ s -
        Polynomial.Chebyshev.U R ((s : ℤ) - 1) ^ s *
          Polynomial.Chebyshev.T R (s : ℤ) ^ (r - s) := by
  simp [integerPolynomial]

/-- The value at one is the difference of the original natural powers. -/
theorem integerPolynomial_eval_one (r s : ℕ) :
    (integerPolynomial r s).eval 1 = (r : ℤ) ^ s - (s : ℤ) ^ s := by
  simp [integerPolynomial]

/-- The polynomial is positive at one whenever `0 < s < r`. -/
theorem integerPolynomial_eval_one_pos {r s : ℕ} (hs : 0 < s) (hsr : s < r) :
    0 < (integerPolynomial r s).eval 1 := by
  rw [integerPolynomial_eval_one]
  apply sub_pos.mpr
  exact pow_lt_pow_left₀ (by exact_mod_cast hsr)
    (by exact_mod_cast (Nat.zero_le s)) (Nat.ne_of_gt hs)

/-- Nonvanishing under a weaker condition than the source parameter range. -/
theorem integerPolynomial_ne_zero {r s : ℕ} (hs : 0 < s) (hsr : s < r) :
    integerPolynomial r s ≠ 0 := by
  intro hz
  have h := integerPolynomial_eval_one_pos hs hsr
  rw [hz, Polynomial.eval_zero] at h
  exact lt_irrefl _ h

theorem rationalPolynomial_eval (r s : ℕ) (x : ℚ) :
    (rationalPolynomial r s).eval x =
      (Polynomial.Chebyshev.U ℚ ((r : ℤ) - 1)).eval x ^ s -
        (Polynomial.Chebyshev.U ℚ ((s : ℤ) - 1)).eval x ^ s *
          (Polynomial.Chebyshev.T ℚ (s : ℤ)).eval x ^ (r - s) := by
  simp [rationalPolynomial, integerPolynomial_map]

theorem realPolynomial_eval (r s : ℕ) (x : ℝ) :
    (realPolynomial r s).eval x =
      (Polynomial.Chebyshev.U ℝ ((r : ℤ) - 1)).eval x ^ s -
        (Polynomial.Chebyshev.U ℝ ((s : ℤ) - 1)).eval x ^ s *
          (Polynomial.Chebyshev.T ℝ (s : ℤ)).eval x ^ (r - s) := by
  simp [realPolynomial, integerPolynomial_map]

theorem rationalPolynomial_eval_one (r s : ℕ) :
    (rationalPolynomial r s).eval 1 = (r : ℚ) ^ s - (s : ℚ) ^ s := by
  simp [rationalPolynomial_eval]

theorem realPolynomial_eval_one (r s : ℕ) :
    (realPolynomial r s).eval 1 = (r : ℝ) ^ s - (s : ℝ) ^ s := by
  simp [realPolynomial_eval]

theorem rationalPolynomial_ne_zero {r s : ℕ} (hs : 0 < s) (hsr : s < r) :
    rationalPolynomial r s ≠ 0 := by
  exact (Polynomial.map_ne_zero_iff (Int.cast_injective :
    Function.Injective (Int.castRingHom ℚ))).mpr (integerPolynomial_ne_zero hs hsr)

theorem realPolynomial_ne_zero {r s : ℕ} (hs : 0 < s) (hsr : s < r) :
    realPolynomial r s ≠ 0 := by
  exact (Polynomial.map_ne_zero_iff (Int.cast_injective :
    Function.Injective (Int.castRingHom ℝ))).mpr (integerPolynomial_ne_zero hs hsr)

/-- Evaluating the rational polynomial in the reals agrees with its real image. -/
theorem rationalPolynomial_aeval (r s : ℕ) (x : ℝ) :
    Polynomial.aeval x (rationalPolynomial r s) = (realPolynomial r s).eval x := by
  have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext z
    simp
  rw [← Polynomial.eval_map_algebraMap, rationalPolynomial, Polynomial.map_map, hcomp]
  rfl

end CF.P01.RationalParameter
