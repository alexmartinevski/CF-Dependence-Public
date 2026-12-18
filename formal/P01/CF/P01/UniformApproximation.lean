import CF.P01.UniformApproximationValue
import CF.P01.UniformApproximationAngle

/-!
# P01 A12: the complete source uniform approximation

Both inequalities have their original domain `d >= 4` and natural source
coefficients. The bridge to the original integer sharp constant is retained.
-/

namespace CF.P01.UniformApproximation

open CF.P01.ContinuousBranch

theorem source_uniform_approximation {d : ℕ} (hd : 4 ≤ d) :
    (0 < sharpScalarConstant d - trialConstant d ∧
      sharpScalarConstant d - trialConstant d ≤ Real.pi ^ 6 / (4 * (d : ℝ) ^ 4)) ∧
    (0 < trialAngle d - delta (d : ℝ) ∧
      trialAngle d - delta (d : ℝ) ≤ Real.pi ^ 3 / (2 * (d : ℝ) ^ 2)) := by
  rw [← constant_natCast (d := d) (by omega : 2 ≤ d)]
  exact ⟨source_uniform_value hd, source_uniform_angle hd⟩

end CF.P01.UniformApproximation

#print axioms CF.P01.UniformApproximation.source_uniform_approximation
