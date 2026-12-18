import CF.P01.ChebyshevFourthNorm

/-!
# P01 R81: exact third Chebyshev norm C_3 = 2/sqrt(3)

The source critical-polynomial corollary gives C_3=2/sqrt(3).
This proof uses the exact cubic factorization
  2 - 3*y + y^3 = (y-1)^2*(y+2), y=sqrt(3)*x.
No numerical root isolation, interval approximation, or certificate.
-/

namespace CF.P01

def cubicScalarGap (x : ℝ) : ℝ := 3 * x - 3 * x ^ 3

def thirdChebyshev (x : ℝ) : ℝ := 4 * x ^ 3 - 3 * x

theorem thirdChebyshev_sub_power (x : ℝ) :
    thirdChebyshev x - x ^ 3 = -cubicScalarGap x := by
  unfold thirdChebyshev cubicScalarGap
  ring

/-- The natural-coefficient factorization behind the sharp C_3. -/
theorem cubic_scalar_factor_identity (x : ℝ) :
    2 - Real.sqrt 3 * cubicScalarGap x =
      (Real.sqrt 3 * x - 1) ^ 2 * (Real.sqrt 3 * x + 2) := by
  have ha2 : (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  have ha3 : (Real.sqrt (3 : ℝ)) ^ 3 = 3 * Real.sqrt 3 := by
    calc
      (Real.sqrt (3 : ℝ)) ^ 3 =
          (Real.sqrt (3 : ℝ)) ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [ha2]
  have hpow :
      (Real.sqrt 3 * x) ^ 3 = 3 * Real.sqrt 3 * x ^ 3 := by
    rw [mul_pow, ha3]
  unfold cubicScalarGap
  calc
    2 - Real.sqrt 3 * (3 * x - 3 * x ^ 3) =
        2 - 3 * Real.sqrt 3 * x +
          (Real.sqrt 3 * x) ^ 3 := by rw [hpow]; ring
    _ = (Real.sqrt 3 * x - 1) ^ 2 *
          (Real.sqrt 3 * x + 2) := by ring

/-- The sharp global cubic scalar upper bound for x >= 0. -/
theorem cubicScalarGap_le (x : ℝ) (hx : 0 ≤ x) :
    cubicScalarGap x ≤ 2 / Real.sqrt 3 := by
  have ha : 0 < Real.sqrt (3 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  have hroot : 0 ≤ Real.sqrt (3 : ℝ) * x :=
    mul_nonneg ha.le hx
  have hfactor :
      0 ≤ (Real.sqrt 3 * x - 1) ^ 2 *
        (Real.sqrt 3 * x + 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hidentity := cubic_scalar_factor_identity x
  have hmul : Real.sqrt 3 * cubicScalarGap x ≤ 2 := by
    linarith
  have hmul' : cubicScalarGap x * Real.sqrt 3 ≤ 2 := by
    nlinarith [hmul]
  exact (le_div_iff₀ ha).2 hmul'

/-- On the unit interval the cubic gap is nonnegative. -/
theorem cubicScalarGap_nonneg_unit
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ cubicScalarGap x := by
  have hs : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hfactor : 0 ≤ x * (1 - x ^ 2) :=
    mul_nonneg hx0 (by linarith)
  unfold cubicScalarGap
  nlinarith [hfactor]

theorem cubicScalarGap_neg (x : ℝ) :
    cubicScalarGap (-x) = -cubicScalarGap x := by
  unfold cubicScalarGap
  ring

/-- Whole Chebyshev interval, not only first-quadrant angles. -/
theorem cubicScalarGap_abs_le
    (x : ℝ) (hx : |x| ≤ 1) :
    |cubicScalarGap x| ≤ 2 / Real.sqrt 3 := by
  rcases abs_le.mp hx with ⟨hxlo, hxhi⟩
  by_cases hx0 : 0 ≤ x
  · have hnonneg := cubicScalarGap_nonneg_unit x hx0 hxhi
    rw [abs_of_nonneg hnonneg]
    exact cubicScalarGap_le x hx0
  · have hy0 : 0 ≤ -x := by linarith
    have hy1 : -x ≤ 1 := by linarith
    have hnonneg := cubicScalarGap_nonneg_unit (-x) hy0 hy1
    have hupper := cubicScalarGap_le (-x) hy0
    rw [cubicScalarGap_neg] at hnonneg hupper
    rw [abs_of_nonpos (by linarith : cubicScalarGap x ≤ 0)]
    linarith

/-- Exact optimal value at x=1/sqrt(3). -/
theorem cubicScalarGap_attainment :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      cubicScalarGap x = 2 / Real.sqrt 3 := by
  let a : ℝ := Real.sqrt 3
  let x : ℝ := 1 / a
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.2 (by norm_num)
  have ha2 : a ^ 2 = 3 := by
    dsimp [a]
    exact Real.sq_sqrt (by norm_num)
  have ha1 : 1 ≤ a := by nlinarith [ha2]
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact (div_le_iff₀ ha).2 (by linarith)
  have hax : a * x = 1 := by
    dsimp [x]
    field_simp [ne_of_gt ha]
  have hfac := cubic_scalar_factor_identity x
  have hzero : 2 - a * cubicScalarGap x = 0 := by
    change 2 - a * cubicScalarGap x =
      (a * x - 1) ^ 2 * (a * x + 2) at hfac
    rw [hax] at hfac
    norm_num at hfac ⊢
    linarith
  have heq : cubicScalarGap x = 2 / a := by
    apply (eq_div_iff (ne_of_gt ha)).2
    nlinarith [hzero]
  exact ⟨x, hx0, hx1, heq⟩

/-- The third Chebyshev uniform absolute norm is exactly 2/sqrt(3). -/
theorem thirdChebyshev_norm_sharp :
    (∀ x : ℝ, |x| ≤ 1 →
      |thirdChebyshev x - x ^ 3| ≤ 2 / Real.sqrt 3) ∧
    (∃ x : ℝ, |x| ≤ 1 ∧
      |thirdChebyshev x - x ^ 3| = 2 / Real.sqrt 3) := by
  constructor
  · intro x hx
    rw [thirdChebyshev_sub_power, abs_neg]
    exact cubicScalarGap_abs_le x hx
  · obtain ⟨x, hx0, hx1, heq⟩ :=
      cubicScalarGap_attainment
    refine ⟨x, abs_le.mpr ⟨by linarith, hx1⟩, ?_⟩
    rw [thirdChebyshev_sub_power, abs_neg, heq]
    exact abs_of_nonneg (by positivity)

end CF.P01

#print axioms CF.P01.cubic_scalar_factor_identity
#print axioms CF.P01.cubicScalarGap_le
#print axioms CF.P01.cubicScalarGap_nonneg_unit
#print axioms CF.P01.cubicScalarGap_abs_le
#print axioms CF.P01.cubicScalarGap_attainment
#print axioms CF.P01.thirdChebyshev_norm_sharp
