import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# P01 A15: the exact Gamma distance objects

The complex power is Mathlib's principal branch. Its base has real part one,
so it is the branch continuous from frequency zero used in the source.
-/

namespace CF.P01.GammaDistance

noncomputable def kernel (α t : ℝ) : ℂ :=
  (1 - (t : ℂ) * Complex.I) ^ (-(α : ℂ))

noncomputable def distance (α t : ℝ) : ℝ := ‖1 - kernel α t‖

noncomputable def angularSquare (α θ : ℝ) : ℝ :=
  1 + Real.cos θ ^ (2 * α) - 2 * Real.cos θ ^ α * Real.cos (α * θ)

noncomputable def angleCoord (t : ℝ) : ℝ := Real.arctan |t|

noncomputable def supremum (α : ℝ) : ℝ := sSup (Set.range (distance α))

end CF.P01.GammaDistance
