import CF.P01.RealIntervalDefs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# P01 A16: the exact limiting real unit-interval constant

The natural coefficient `2` is retained literally in the standard analytic
limit `(1-2/d)^d -> exp(-2)`. No dimension restriction is needed for this
limit of the globally defined sequence; the sharp bound itself uses `d >= 2`.
-/

open Filter
open scoped Topology

namespace CF.P01.RealInterval

theorem constant_tendsto :
    Tendsto constant atTop (𝓝 (1 + Real.exp (-2))) := by
  have h := Real.tendsto_one_add_div_pow_exp (-2)
  have h' : Tendsto (fun d : ℕ => (1 - 2 / (d : ℝ)) ^ d)
      atTop (𝓝 (Real.exp (-2))) := by
    simpa only [neg_div, sub_eq_add_neg] using h
  change Tendsto (fun d : ℕ => 1 + (1 - 2 / (d : ℝ)) ^ d)
    atTop (𝓝 (1 + Real.exp (-2)))
  exact tendsto_const_nhds.add h'

end CF.P01.RealInterval

#print axioms CF.P01.RealInterval.constant_tendsto
