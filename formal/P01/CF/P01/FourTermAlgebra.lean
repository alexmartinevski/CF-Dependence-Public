import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# P01 A21: exact coefficient arithmetic for the published four-term expansion

The coefficients of the trial angle logarithm and the cosine term are
treated as real symbolic expressions.  These identities validate the
natural coefficients in the publication, **not** the analytic big-O
remainder.  The analytic Taylor bridges remain separate obligations.
-/

namespace CF.P01.FourTermAlgebra

/-- Coefficients of d*log(cos(pi/(d+1))) in powers u=1/d, with b=pi². -/
noncomputable def logarithmFirst (b : ℝ) : ℝ := -b / 2
noncomputable def logarithmSecond (b : ℝ) : ℝ := b
noncomputable def logarithmThird (b : ℝ) : ℝ := -(3 * b / 2 + b ^ 2 / 12)
noncomputable def logarithmFourth (b : ℝ) : ℝ := 2 * b + b ^ 2 / 3

/-- Coefficients of exp(sum_{j=1}^4 logarithm_j*u^j).
The combinatorial denominators are the exact factorials. -/
noncomputable def exponentialFirst (b : ℝ) : ℝ := logarithmFirst b
noncomputable def exponentialSecond (b : ℝ) : ℝ :=
  logarithmSecond b + logarithmFirst b ^ 2 / 2
noncomputable def exponentialThird (b : ℝ) : ℝ :=
  logarithmThird b + logarithmFirst b * logarithmSecond b +
    logarithmFirst b ^ 3 / 6
noncomputable def exponentialFourth (b : ℝ) : ℝ :=
  logarithmFourth b + logarithmFirst b * logarithmThird b +
    logarithmSecond b ^ 2 / 2 +
    logarithmFirst b ^ 2 * logarithmSecond b / 2 +
    logarithmFirst b ^ 4 / 24

/-- Exact coefficients in the published C_d formula, with the
pi^6/8 optimization correction only in the fourth coefficient. -/
theorem published_coefficients (b : ℝ) :
    exponentialFirst b = -b / 2 ∧
    (-b / 2 + exponentialSecond b) = b * (b + 4) / 8 ∧
    (b + exponentialThird b) = -b * (b ^ 2 + 28 * b + 24) / 48 ∧
    (b ^ 2 / 24 - 3 * b / 2 + exponentialFourth b + b ^ 3 / 8) =
      b * (b ^ 3 + 112 * b ^ 2 + 624 * b + 192) / 384 := by
  dsimp [exponentialFirst, exponentialSecond, exponentialThird, exponentialFourth,
    logarithmFirst, logarithmSecond, logarithmThird, logarithmFourth]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

end CF.P01.FourTermAlgebra

#print axioms CF.P01.FourTermAlgebra.published_coefficients
