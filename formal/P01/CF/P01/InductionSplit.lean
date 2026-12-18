import CF.P01.CenteredCovariance

/-!
# P01 R34: exact induction split and complex triangle inequality

The P01 upper-bound induction (the step preceding equation eq:step)
splits the last coordinate into a centered covariance term and the
previous defect. This is the algebraic and norm-theoretic part of the
induction. Cauchy-Schwarz and angular optimization remain separate.
-/

namespace CF.P01

open MeasureTheory

theorem defect_split_algebra (joint u previous r : ℂ) :
    joint - previous * r =
      (joint - u * r) + r * (u - previous) := by
  ring

theorem defect_split_norm
    (joint u previous : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ‖joint - previous * (r : ℂ)‖ ≤
      ‖joint - u * (r : ℂ)‖ + r * ‖u - previous‖ := by
  rw [defect_split_algebra]
  calc
    ‖(joint - u * (r : ℂ)) + (r : ℂ) * (u - previous)‖ ≤
        ‖joint - u * (r : ℂ)‖ + ‖(r : ℂ) * (u - previous)‖ :=
      norm_add_le _ _
    _ = ‖joint - u * (r : ℂ)‖ + r * ‖u - previous‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem last_coordinate_defect_split
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W Z : Ω → ℂ)
    (previous : ℂ) (r : ℝ)
    (hmean : (∫ ω, Z ω ∂μ) = (r : ℂ)) :
    (∫ ω, W ω * Z ω ∂μ) - previous * (r : ℂ) =
      pairDefect μ W Z + (r : ℂ) * ((∫ ω, W ω ∂μ) - previous) := by
  unfold pairDefect
  rw [hmean]
  ring

theorem last_coordinate_defect_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W Z : Ω → ℂ)
    (previous : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hmean : (∫ ω, Z ω ∂μ) = (r : ℂ)) :
    ‖(∫ ω, W ω * Z ω ∂μ) - previous * (r : ℂ)‖ ≤
      ‖pairDefect μ W Z‖ + r * ‖(∫ ω, W ω ∂μ) - previous‖ := by
  have h := defect_split_norm
    (∫ ω, W ω * Z ω ∂μ)
    (∫ ω, W ω ∂μ) previous r hr
  simpa only [pairDefect, hmean] using h

end CF.P01

#print axioms CF.P01.defect_split_algebra
#print axioms CF.P01.defect_split_norm
#print axioms CF.P01.last_coordinate_defect_split
#print axioms CF.P01.last_coordinate_defect_bound
