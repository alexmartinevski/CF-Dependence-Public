import CF.P01.External.Diaz.Mirror.baker_two_logs

/-!
# P01 A17: algebraic trigonometry and transcendental logarithmic brackets

The external results are proved in the attributed, pinned source modules.
All interfaces here use the standard Mathlib algebraicity predicates.
-/

namespace CF.P01.RationalTranscendence

theorem isAlgebraic_ofReal {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (x : ℂ) := by
  exact hx.algebraMap

theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I :=
  (Complex.isIntegral_I ℚ).isAlgebraic

theorem isAlgebraic_sin_of_cos {t : ℝ} (hc : IsAlgebraic ℚ (Real.cos t)) :
    IsAlgebraic ℚ (Real.sin t) := by
  apply IsAlgebraic.of_pow (n := 2) (by norm_num)
  have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hs]
  exact isAlgebraic_one.sub (hc.pow 2)

theorem isAlgebraic_tan_of_cos {t : ℝ} (hc : IsAlgebraic ℚ (Real.cos t)) :
    IsAlgebraic ℚ (Real.tan t) := by
  rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  exact (isAlgebraic_sin_of_cos hc).mul (IsAlgebraic.inv_iff.mpr hc)

theorem isAlgebraic_exp_angle {t : ℝ} (hc : IsAlgebraic ℚ (Real.cos t)) :
    IsAlgebraic ℚ (Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [Complex.exp_ofReal_mul_I]
  exact (isAlgebraic_ofReal hc).add
    ((isAlgebraic_ofReal (isAlgebraic_sin_of_cos hc)).mul isAlgebraic_I)

theorem isAlgebraic_exp_double_angle {t : ℝ} (hc : IsAlgebraic ℚ (Real.cos t)) :
    IsAlgebraic ℚ (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) := by
  have he : Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) ^ 2 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_ofNat, mul_assoc] using
      Complex.exp_nat_mul ((t : ℂ) * Complex.I) 2
  rw [he]
  exact (isAlgebraic_exp_angle hc).pow 2

theorem isAlgebraic_exp_real_log {c : ℝ} (hc : 0 < c)
    (ha : IsAlgebraic ℚ c) :
    IsAlgebraic ℚ (Complex.exp ((Real.log c : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_exp, Real.exp_log hc]
  exact isAlgebraic_ofReal ha

theorem double_angle_real_log_independent {t c : ℝ} (ht : t ≠ 0)
    (hl : Real.log c ≠ 0) :
    ∀ q r : ℚ,
      (q : ℂ) * (((2 * t : ℝ) : ℂ) * Complex.I) +
        (r : ℂ) * ((Real.log c : ℝ) : ℂ) = 0 → q = 0 ∧ r = 0 := by
  intro q r h
  have him := congrArg Complex.im h
  have hqreal : (q : ℝ) * (2 * t) = 0 := by
    simpa using him
  have hqreal0 : (q : ℝ) = 0 :=
    (mul_eq_zero.mp hqreal).resolve_right (mul_ne_zero (by norm_num) ht)
  have hq : q = 0 := by exact_mod_cast hqreal0
  have hre := congrArg Complex.re h
  have hrreal : (r : ℝ) * Real.log c = 0 := by
    simpa [hq] using hre
  have hrreal0 : (r : ℝ) = 0 := (mul_eq_zero.mp hrreal).resolve_right hl
  have hr : r = 0 := by exact_mod_cast hrreal0
  exact ⟨hq, hr⟩

theorem logarithmic_form_eq (t T c : ℝ) :
    ((T : ℂ) / (2 * Complex.I)) * (((2 * t : ℝ) : ℂ) * Complex.I) +
      1 * ((Real.log c : ℝ) : ℂ) = ((t * T + Real.log c : ℝ) : ℂ) := by
  push_cast
  field_simp

theorem log_exp_double_angle {t : ℝ} (ht : 0 < t) (htpi : t < Real.pi / 2) :
    Complex.log (Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I)) =
      (((2 * t : ℝ) : ℂ) * Complex.I) := by
  apply Complex.log_exp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, zero_mul, add_zero]
    linarith [Real.pi_pos]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_one, zero_mul, add_zero]
    linarith

theorem transcendental_mul_of_nonzero_algebraic {a b : ℝ}
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (hb : Transcendental ℚ b) :
    Transcendental ℚ (a * b) := by
  intro hab
  apply hb
  have h := (IsAlgebraic.inv_iff.mpr ha).mul hab
  simpa [ha0] using h


/-- A nonzero real angle with algebraic cosine is transcendental. -/
theorem angle_transcendental_of_isAlgebraic_cos {t : ℝ}
    (ht : t ≠ 0) (hc : IsAlgebraic ℚ (Real.cos t)) :
    Transcendental ℚ t := by
  intro ha
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have h := Diaz.hermite_lindemann
    (mul_ne_zero htC Complex.I_ne_zero) (isAlgebraic_exp_angle hc)
  exact h ((isAlgebraic_ofReal ha).mul isAlgebraic_I)

/-- The angular envelope bracket is transcendental on the positive quadrant
whenever its cosine is algebraic. This interface does not restrict the angle
to a particular stationary family. -/
theorem envelopeBracket_transcendental_of_isAlgebraic_cos {t : ℝ}
    (ht : 0 < t) (htpi : t < Real.pi / 2)
    (hc : IsAlgebraic ℚ (Real.cos t)) :
    Transcendental ℚ (t * Real.tan t + Real.log (Real.cos t)) := by
  have hcpos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htpi⟩
  have hcone : Real.cos t < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := t)
        (by norm_num) (by linarith [Real.pi_pos]) ht
  have hlog : Real.log (Real.cos t) ≠ 0 :=
    (Real.log_neg hcpos hcone).ne
  have ha : IsAlgebraic ℚ ((Real.tan t : ℂ) / (2 * Complex.I)) := by
    rw [div_eq_mul_inv]
    exact (isAlgebraic_ofReal (isAlgebraic_tan_of_cos hc)).mul
      (IsAlgebraic.inv_iff.mpr ((isAlgebraic_natCast 2).mul isAlgebraic_I))
  have hB := Diaz.baker_two_logs
    (((2 * t : ℝ) : ℂ) * Complex.I) ((Real.log (Real.cos t) : ℝ) : ℂ)
    ((Real.tan t : ℂ) / (2 * Complex.I)) 1
    (isAlgebraic_exp_double_angle hc)
    (isAlgebraic_exp_real_log hcpos hc)
    (double_angle_real_log_independent ht.ne' hlog)
    ha isAlgebraic_one (by simp)
  rw [logarithmic_form_eq] at hB
  intro halg
  exact hB (isAlgebraic_ofReal halg)

end CF.P01.RationalTranscendence

