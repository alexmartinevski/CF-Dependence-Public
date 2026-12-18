import CF.P01.RationalParameterDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# P01 A17 — exact Chebyshev identities for every rational parameter

The identities retain the canonical first- and second-kind polynomials.
The source's natural powers follow from the positive real-power identity;
no root choices or numerical isolation are used.
-/

namespace CF.P01.RationalParameter

open Polynomial.Chebyshev

/-- The denominator-index first-kind value is the original critical cosine. -/
theorem T_denominator_eval {r s : ℕ} (hs : 0 < s) :
    (T ℝ (s : ℤ)).eval (rootCos r s) = criticalCos r s := by
  rw [rootCos, T_real_cos]
  simpa only [Int.cast_natCast, denominator_mul_dividedAngle hs, criticalCos]

/-- The numerator-index first-kind value gives the second cosine in C(p). -/
theorem T_numerator_eval (r s : ℕ) :
    (T ℝ (r : ℤ)).eval (rootCos r s) =
      Real.cos (parameter r s * ContinuousBranch.angle (parameter r s)) := by
  rw [rootCos, T_real_cos]
  simp only [Int.cast_natCast, numerator_mul_dividedAngle]

/-- The exact second-kind identity with any natural numerator. -/
theorem U_eval_mul_sin (n r s : ℕ) :
    (U ℝ ((n : ℤ) - 1)).eval (rootCos r s) * Real.sin (dividedAngle r s) =
      Real.sin ((n : ℝ) * dividedAngle r s) := by
  simpa only [rootCos, Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel]
    using U_real_cos (dividedAngle r s) ((n : ℤ) - 1)

theorem U_denominator_eval_mul_sin {r s : ℕ} (hs : 0 < s) :
    (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) * Real.sin (dividedAngle r s) =
      Real.sin (ContinuousBranch.angle (parameter r s)) := by
  rw [U_eval_mul_sin, denominator_mul_dividedAngle hs]

theorem U_numerator_eval_mul_sin (r s : ℕ) :
    (U ℝ ((r : ℤ) - 1)).eval (rootCos r s) * Real.sin (dividedAngle r s) =
      Real.sin (parameter r s * ContinuousBranch.angle (parameter r s)) := by
  rw [U_eval_mul_sin, numerator_mul_dividedAngle]

/-- The denominator in the source formula is strictly positive. -/
theorem U_denominator_pos {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    0 < (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) := by
  have h : 0 < (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) *
      Real.sin (dividedAngle r s) := by
    rw [U_denominator_eval_mul_sin hs]
    exact criticalSin_pos hs hrs
  exact (mul_pos_iff_of_pos_right (sin_dividedAngle_pos hs hrs)).1 h

/-- The unpowered stationary Chebyshev relation, with its original real exponent. -/
theorem U_stationary {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    (U ℝ ((r : ℤ) - 1)).eval (rootCos r s) =
      (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) *
        criticalCos r s ^ (parameter r s - 1) := by
  apply mul_right_cancel₀ (sin_dividedAngle_pos hs hrs).ne'
  calc
    (U ℝ ((r : ℤ) - 1)).eval (rootCos r s) * Real.sin (dividedAngle r s) =
        Real.sin (parameter r s * ContinuousBranch.angle (parameter r s)) :=
      U_numerator_eval_mul_sin r s
    _ = Real.sin (ContinuousBranch.angle (parameter r s)) *
        criticalCos r s ^ (parameter r s - 1) :=
      ContinuousBranch.stationary_angle (parameter_gt_two hs hrs)
    _ = ((U ℝ ((s : ℤ) - 1)).eval (rootCos r s) *
        Real.sin (dividedAngle r s)) * criticalCos r s ^ (parameter r s - 1) := by
      rw [U_denominator_eval_mul_sin hs]
    _ = ((U ℝ ((s : ℤ) - 1)).eval (rootCos r s) *
        criticalCos r s ^ (parameter r s - 1)) * Real.sin (dividedAngle r s) := by
      ring

/-- Clearing the positive rational denominator gives the source's natural exponent. -/
theorem stationary_rpow_nat_power {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    (criticalCos r s ^ (parameter r s - 1)) ^ s = criticalCos r s ^ (r - s) := by
  have hexp : (parameter r s - 1) * (s : ℝ) = ((r - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (denominator_lt_numerator hs hrs).le]
    unfold parameter
    field_simp [show (s : ℝ) ≠ 0 by exact_mod_cast hs.ne']
    <;> ring
  calc
    (criticalCos r s ^ (parameter r s - 1)) ^ s =
        criticalCos r s ^ ((parameter r s - 1) * (s : ℝ)) :=
      (Real.rpow_mul_natCast (criticalCos_pos hs hrs).le _ s).symm
    _ = criticalCos r s ^ (((r - s : ℕ) : ℝ)) := by rw [hexp]
    _ = criticalCos r s ^ (r - s) := Real.rpow_natCast _ _

/-- The exact powered relation underlying the integer polynomial certificate. -/
theorem stationarity_power {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    (U ℝ ((r : ℤ) - 1)).eval (rootCos r s) ^ s =
      (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) ^ s * criticalCos r s ^ (r - s) := by
  rw [U_stationary hs hrs, mul_pow, stationary_rpow_nat_power hs hrs]

/-- The original real power has a rational expression in polynomial values. -/
theorem critical_rpow_eq {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    criticalCos r s ^ parameter r s =
      criticalCos r s * (U ℝ ((r : ℤ) - 1)).eval (rootCos r s) /
        (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) := by
  rw [U_stationary hs hrs]
  have hpow : criticalCos r s ^ parameter r s =
      criticalCos r s * criticalCos r s ^ (parameter r s - 1) := by
    calc
      _ = criticalCos r s ^ (1 + (parameter r s - 1)) := by congr 1; ring
      _ = criticalCos r s ^ (1 : ℝ) * criticalCos r s ^ (parameter r s - 1) :=
        Real.rpow_add (criticalCos_pos hs hrs) _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hpow]
  field_simp [(U_denominator_pos hs hrs).ne']
  <;> ring

/-- The complete exact formula for the accepted continuous sharp constant. -/
theorem constant_eq_chebyshev {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    ContinuousBranch.constant (parameter r s) =
      (T ℝ (s : ℤ)).eval (rootCos r s) *
          (U ℝ ((r : ℤ) - 1)).eval (rootCos r s) /
        (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) -
      (T ℝ (r : ℤ)).eval (rootCos r s) := by
  rw [T_denominator_eval hs, T_numerator_eval]
  change criticalCos r s ^ parameter r s -
      Real.cos (parameter r s * ContinuousBranch.angle (parameter r s)) = _
  rw [critical_rpow_eq hs hrs]

/-- The source formula with the second-kind ratio kept as one factor. -/
theorem constant_eq_chebyshev_ratio {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    ContinuousBranch.constant (parameter r s) =
      (T ℝ (s : ℤ)).eval (rootCos r s) *
        ((U ℝ ((r : ℤ) - 1)).eval (rootCos r s) /
          (U ℝ ((s : ℤ) - 1)).eval (rootCos r s)) -
      (T ℝ (r : ℤ)).eval (rootCos r s) := by
  rw [constant_eq_chebyshev hs hrs]
  ring

#print axioms U_denominator_pos
#print axioms stationarity_power
#print axioms constant_eq_chebyshev_ratio

end CF.P01.RationalParameter
