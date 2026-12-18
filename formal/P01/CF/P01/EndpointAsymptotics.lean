import CF.P01.LargeParameter
import CF.P01.LowerEndpoint

/-!
# P01: the full source endpoint proposition

The exact large-parameter and lower-endpoint statements are assembled here.
Whole-paper independent source/Lean review is a separate final-stage task.
-/

namespace CF.P01

open Set Filter Asymptotics
open scoped Topology
open ContinuousBranch

/-- All five expansions and the smoothness assertion of prop:asymptotics. -/
theorem source_endpoint_asymptotics :
    ((fun p : ℝ => angle p -
        (Real.pi / (p + 1) + Real.pi ^ 3 / (2 * p ^ 3)))
      =O[atTop] (fun p => (1 / p) ^ 4)) ∧
    ((fun p : ℝ => constant p -
        (Real.cos (Real.pi / (p + 1)) +
          Real.rpow (Real.cos (Real.pi / (p + 1))) p + Real.pi ^ 6 / (8 * p ^ 4)))
      =O[atTop] (fun p => (1 / p) ^ 5)) ∧
    ((fun p : ℝ => constant p - (2 - Real.pi ^ 2 / (2 * p)))
      =O[atTop] (fun p => (1 / p) ^ 2)) ∧
    ((fun ε : ℝ => constant (2 + ε) -
      (1 + (Real.pi ^ 2 / 8) * ε ^ 2 + (Real.pi ^ 2 / 4) * ε ^ 3 *
        (Real.log ε + Real.log (Real.pi / 2) - 1)))
      =O[𝓝[>] 0] (fun ε => ε ^ 4 * (Real.log ε) ^ 2)) ∧
    ((fun ε : ℝ => deriv constant (2 + ε) - (Real.pi ^ 2 / 4) * ε)
      =O[𝓝[>] 0] (fun ε => ε ^ 2 * |Real.log ε|)) ∧
    ContDiffOn ℝ 1 LowerEndpoint.extendedConstant (Ioi 1) ∧
    ¬ ContDiffAt ℝ 2 LowerEndpoint.extendedConstant 2 :=
  ⟨LargeParameter.source_angle_expansion, LargeParameter.source_value_gain_expansion,
    LargeParameter.source_constant_expansion, LowerEndpoint.source_value_expansion,
    LowerEndpoint.source_derivative_expansion, LowerEndpoint.source_contDiffOn_extendedConstant,
    LowerEndpoint.source_not_contDiffAt_two_extendedConstant⟩

end CF.P01

#print axioms CF.P01.source_endpoint_asymptotics
