import CF.P01.AngleInductionCore

/-!
# P01 R48: reverse triangle and the complex-to-scalar induction bridge

The source P01 profile proof uses t=|u-R'| and the reverse
triangle inequality to show |R'-t| <= |u|. This module proves
that inequality, then combines its square-root consequence with
the exact non-saturated angular lemma from R47.
This is analytic and does not impose independence.
-/

namespace CF.P01

/-- Sharp reverse triangle inequality adapted to a nonnegative
    real reference mean R and its complex perturbation u. -/
theorem profile_reverse_triangle_reference
    (u : ℂ) (R t : ℝ) (hR : 0 ≤ R)
    (ht : t = ‖u - (R : ℂ)‖) :
    |R - t| ≤ ‖u‖ := by
  have hnR : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  have hlt : t ≤ ‖u‖ + R := by
    calc
      t = ‖u - (R : ℂ)‖ := ht
      _ ≤ ‖u‖ + ‖(R : ℂ)‖ := norm_sub_le _ _
      _ = ‖u‖ + R := by rw [hnR]
  have hrt : R ≤ t + ‖u‖ := by
    calc
      R = ‖(R : ℂ)‖ := hnR.symm
      _ = ‖((R : ℂ) - u) + u‖ := by simp
      _ ≤ ‖(R : ℂ) - u‖ + ‖u‖ := norm_add_le _ _
      _ = t + ‖u‖ := by
        rw [norm_sub_rev, ← ht]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Source P01 lines 140–149: the square-root covariance budget
    is dominated by the sharp final angular bound.
    This theorem is the complex-valued analytic induction hinge.
    The prior-dimensional induction estimate is precisely hbudget. -/
theorem profile_unsaturated_complex_angle_step
    (u : ℂ) (R t θ S : ℝ)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (ht0 : 0 ≤ t) (hθ0 : 0 ≤ θ) (hS0 : 0 ≤ S)
    (htotal : θ + S ≤ Real.pi)
    (hbudget : t ≤ R - Real.cos S)
    (ht : t = ‖u - (R : ℂ)‖) :
    Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
        Real.cos θ * t ≤
      R * Real.cos θ - Real.cos (θ + S) := by
  have hAbs : |R - t| ≤ ‖u‖ :=
    profile_reverse_triangle_reference u R t hR0 ht
  have hSquare : (R - t) ^ 2 ≤ ‖u‖ ^ 2 := by
    rcases le_total 0 (R - t) with hpos | hneg
    · have hle : R - t ≤ ‖u‖ := by
        simpa only [abs_of_nonneg hpos] using hAbs
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (add_nonneg (norm_nonneg u) hpos)]
    · have hle : -(R - t) ≤ ‖u‖ := by
        simpa only [abs_of_nonpos hneg] using hAbs
      have hn : 0 ≤ -(R - t) := neg_nonneg.mpr hneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (add_nonneg (norm_nonneg u) hn)]
  have hRoot : Real.sqrt (1 - ‖u‖ ^ 2) ≤
      Real.sqrt (1 - (R - t) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [hSquare])
  have hθπ : θ ≤ Real.pi := by linarith
  have hSin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hNum := profile_unsaturated_scalar_step
    R t θ S hR1 ht0 hθ0 hS0 htotal hbudget
  calc
    Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
        Real.cos θ * t ≤
      Real.sin θ * Real.sqrt (1 - (R - t) ^ 2) +
        Real.cos θ * t :=
      by
        have hMul : Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) ≤
            Real.sin θ * Real.sqrt (1 - (R - t) ^ 2) :=
          mul_le_mul_of_nonneg_left hRoot hSin
        linarith only [hMul]
    _ ≤ R * Real.cos θ - Real.cos (θ + S) := hNum

end CF.P01

#print axioms CF.P01.profile_reverse_triangle_reference
#print axioms CF.P01.profile_unsaturated_complex_angle_step
