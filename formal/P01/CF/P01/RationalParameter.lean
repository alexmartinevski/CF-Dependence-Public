import CF.P01.RationalAlgebraicity
import CF.P01.RationalTranscendence

/-!
# P01 A17: the complete rational parameter proposition

All conclusions refer to the accepted ContinuousBranch objects. Natural
coordinates need not be reduced; the rational-number wrappers cover every
rational parameter strictly greater than two.
-/

namespace CF.P01.RationalParameter

open Polynomial.Chebyshev

/-- Hermite--Lindemann applies to the original selected angle. -/
theorem angle_transcendental {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    Transcendental ℚ (ContinuousBranch.angle (parameter r s)) :=
  RationalTranscendence.angle_transcendental_of_isAlgebraic_cos
    (ContinuousBranch.angle_pos (parameter_gt_two hs hrs)).ne'
    (isAlgebraic_criticalCos hs hrs)

/-- The exact angular envelope bracket is transcendental. -/
theorem envelopeBracket_transcendental {r s : ℕ} (hs : 0 < s)
    (hrs : 2 * s < r) :
    Transcendental ℚ
      (ContinuousBranch.envelopeBracket (ContinuousBranch.angle (parameter r s))) := by
  exact RationalTranscendence.envelopeBracket_transcendental_of_isAlgebraic_cos
    (ContinuousBranch.angle_pos (parameter_gt_two hs hrs))
    (ContinuousBranch.angle_lt_half_pi (parameter_gt_two hs hrs))
    (isAlgebraic_criticalCos hs hrs)

/-- Baker's theorem proves transcendence of the actual derivative. -/
theorem deriv_constant_transcendental {r s : ℕ} (hs : 0 < s)
    (hrs : 2 * s < r) :
    Transcendental ℚ (deriv ContinuousBranch.constant (parameter r s)) := by
  rw [(ContinuousBranch.hasDerivAt_constant (parameter_gt_two hs hrs)).deriv]
  exact RationalTranscendence.transcendental_mul_of_nonzero_algebraic
    (isAlgebraic_critical_rpow hs hrs) (critical_rpow_pos hs hrs).ne'
    (envelopeBracket_transcendental hs hrs)

/-- The logarithmic identity of the source holds on the whole real branch. -/
theorem derivative_logarithmic_identity {p : ℝ} (hp : 2 < p) :
    ((deriv ContinuousBranch.constant p /
      Real.cos (ContinuousBranch.angle p) ^ p : ℝ) : ℂ) =
      ((Real.tan (ContinuousBranch.angle p) : ℂ) / (2 * Complex.I)) *
        Complex.log (Complex.exp
          (((2 * ContinuousBranch.angle p : ℝ) : ℂ) * Complex.I)) +
        ((Real.log (Real.cos (ContinuousBranch.angle p)) : ℝ) : ℂ) := by
  have ha := (ContinuousBranch.angle_spec hp).1
  have hc := ContinuousBranch.cos_pos_on_domain hp ⟨ha.1.le, ha.2.le⟩
  have hD : Real.cos (ContinuousBranch.angle p) ^ p ≠ 0 :=
    (Real.rpow_pos_of_pos hc p).ne'
  rw [(ContinuousBranch.hasDerivAt_constant hp).deriv]
  rw [mul_div_cancel_left₀ _ hD]
  rw [RationalTranscendence.log_exp_double_angle
    (ContinuousBranch.angle_pos hp) (ContinuousBranch.angle_lt_half_pi hp)]
  simpa only [one_mul] using
    (RationalTranscendence.logarithmic_form_eq
      (ContinuousBranch.angle p) (Real.tan (ContinuousBranch.angle p))
      (Real.cos (ContinuousBranch.angle p))).symm

/-- The nonvanishing used by the original logarithmic argument follows from
the previously proved strict positivity of the derivative. -/
theorem derivative_div_rpow_pos {p : ℝ} (hp : 2 < p) :
    0 < deriv ContinuousBranch.constant p /
      Real.cos (ContinuousBranch.angle p) ^ p := by
  have ha := (ContinuousBranch.angle_spec hp).1
  exact div_pos (ContinuousBranch.deriv_constant_pos hp)
    (Real.rpow_pos_of_pos
      (ContinuousBranch.cos_pos_on_domain hp ⟨ha.1.le, ha.2.le⟩) p)

/-- Canonical natural coordinates for every rational parameter in the source domain. -/
theorem rat_natural_coordinates {q : ℚ} (hq : 2 < q) :
    0 < q.den ∧ 2 * q.den < q.num.natAbs ∧
      parameter q.num.natAbs q.den = (q : ℝ) := by
  have hs : 0 < q.den := q.den_pos
  have hn : (q.num.natAbs : ℤ) = q.num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (by linarith))
  have he : parameter q.num.natAbs q.den = (q : ℝ) := by
    unfold parameter
    rw [Rat.cast_def]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hn
  have hp : 2 < parameter q.num.natAbs q.den := by
    rw [he]
    exact_mod_cast hq
  have hrsReal : (2 : ℝ) * (q.den : ℝ) < (q.num.natAbs : ℝ) :=
    (lt_div_iff₀ (show (0 : ℝ) < (q.den : ℝ) by exact_mod_cast hs)).mp hp
  exact ⟨hs, by exact_mod_cast hrsReal, he⟩

theorem isAlgebraic_constant_rat {q : ℚ} (hq : 2 < q) :
    IsAlgebraic ℚ (ContinuousBranch.constant (q : ℝ)) := by
  obtain ⟨hs, hrs, he⟩ := rat_natural_coordinates hq
  rw [← he]
  exact isAlgebraic_constant hs hrs

theorem angle_transcendental_rat {q : ℚ} (hq : 2 < q) :
    Transcendental ℚ (ContinuousBranch.angle (q : ℝ)) := by
  obtain ⟨hs, hrs, he⟩ := rat_natural_coordinates hq
  rw [← he]
  exact angle_transcendental hs hrs

theorem deriv_constant_transcendental_rat {q : ℚ} (hq : 2 < q) :
    Transcendental ℚ (deriv ContinuousBranch.constant (q : ℝ)) := by
  obtain ⟨hs, hrs, he⟩ := rat_natural_coordinates hq
  rw [← he]
  exact deriv_constant_transcendental hs hrs

end CF.P01.RationalParameter

namespace CF.P01

open Polynomial.Chebyshev RationalParameter

/-- The complete source proposition, including its nonzero integer-polynomial
witness and all three algebraicity/transcendence conclusions. -/
theorem source_rational_parameter {r s : ℕ} (hs : 0 < s) (hrs : 2 * s < r) :
    integerPolynomial r s ≠ 0 ∧
    (U ℝ ((r : ℤ) - 1)).eval (rootCos r s) ^ s -
        (U ℝ ((s : ℤ) - 1)).eval (rootCos r s) ^ s *
          (T ℝ (s : ℤ)).eval (rootCos r s) ^ (r - s) = 0 ∧
    ContinuousBranch.constant (parameter r s) =
      (T ℝ (s : ℤ)).eval (rootCos r s) *
        ((U ℝ ((r : ℤ) - 1)).eval (rootCos r s) /
          (U ℝ ((s : ℤ) - 1)).eval (rootCos r s)) -
        (T ℝ (r : ℤ)).eval (rootCos r s) ∧
    IsAlgebraic ℚ (ContinuousBranch.constant (parameter r s)) ∧
    Transcendental ℚ (ContinuousBranch.angle (parameter r s)) ∧
    Transcendental ℚ (deriv ContinuousBranch.constant (parameter r s)) := by
  refine ⟨integerPolynomial_ne_zero hs (denominator_lt_numerator hs hrs), ?_,
    constant_eq_chebyshev_ratio hs hrs, isAlgebraic_constant hs hrs,
    angle_transcendental hs hrs, deriv_constant_transcendental hs hrs⟩
  rw [← realPolynomial_eval]
  exact realPolynomial_eval_root hs hrs

/-- Direct rational-number form, with canonical numerator and denominator. -/
theorem source_rational_parameter_rat {q : ℚ} (hq : 2 < q) :
    let r := q.num.natAbs
    let s := q.den
    let x := Real.cos (ContinuousBranch.angle (q : ℝ) / (s : ℝ))
    integerPolynomial r s ≠ 0 ∧
    (U ℝ ((r : ℤ) - 1)).eval x ^ s -
        (U ℝ ((s : ℤ) - 1)).eval x ^ s *
          (T ℝ (s : ℤ)).eval x ^ (r - s) = 0 ∧
    ContinuousBranch.constant (q : ℝ) =
      (T ℝ (s : ℤ)).eval x *
        ((U ℝ ((r : ℤ) - 1)).eval x / (U ℝ ((s : ℤ) - 1)).eval x) -
        (T ℝ (r : ℤ)).eval x ∧
    IsAlgebraic ℚ (ContinuousBranch.constant (q : ℝ)) ∧
    Transcendental ℚ (ContinuousBranch.angle (q : ℝ)) ∧
    Transcendental ℚ (deriv ContinuousBranch.constant (q : ℝ)) := by
  obtain ⟨hs, hrs, he⟩ := rat_natural_coordinates hq
  simpa only [rootCos, dividedAngle, he] using source_rational_parameter hs hrs

end CF.P01

