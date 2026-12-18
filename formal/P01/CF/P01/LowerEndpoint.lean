import CF.P01.LowerEndpointValue
import CF.P01.LowerEndpointDerivative
import CF.P01.LowerEndpointGluing

/-!
# P01 A14: both lower-endpoint expansions and the exact smoothness class

The source formulas are combined with unconditional gluing consequences.  The
constant left extension is a separate object, preserving the old branch.
-/

namespace CF.P01.LowerEndpoint

open Set Filter Asymptotics
open scoped Topology

theorem contDiff_extendedConstant : ContDiff ℝ 1 extendedConstant :=
  (source_extension_of_limits value_slope_tendsto_zero derivative_div_tendsto_half_pi_sq).1

theorem source_contDiffOn_extendedConstant :
    ContDiffOn ℝ 1 extendedConstant (Ioi 1) :=
  contDiff_extendedConstant.contDiffOn

theorem hasDerivAt_extendedConstant_two : HasDerivAt extendedConstant 0 2 :=
  hasDerivAt_extendRight_endpoint ContinuousBranch.constant 2 1 value_slope_tendsto_zero

@[simp] theorem deriv_extendedConstant_two : deriv extendedConstant 2 = 0 :=
  hasDerivAt_extendedConstant_two.deriv

theorem not_differentiableAt_deriv_extendedConstant :
    ¬ DifferentiableAt ℝ (deriv extendedConstant) 2 :=
  (source_extension_of_limits value_slope_tendsto_zero derivative_div_tendsto_half_pi_sq).2.2.1

theorem source_not_contDiffAt_two_extendedConstant :
    ¬ ContDiffAt ℝ 2 extendedConstant 2 :=
  (source_extension_of_limits value_slope_tendsto_zero derivative_div_tendsto_half_pi_sq).2.2.2

theorem source_lower_endpoint_expansions :
    ((fun ε : ℝ => ContinuousBranch.constant (2 + ε) -
      (1 + (Real.pi ^ 2 / 8) * ε ^ 2 + (Real.pi ^ 2 / 4) * ε ^ 3 *
        (Real.log ε + Real.log (Real.pi / 2) - 1)))
      =O[𝓝[>] 0] (fun ε => ε ^ 4 * (Real.log ε) ^ 2)) ∧
    ((fun ε : ℝ => deriv ContinuousBranch.constant (2 + ε) -
      (Real.pi ^ 2 / 4) * ε) =O[𝓝[>] 0] (fun ε => ε ^ 2 * |Real.log ε|)) ∧
    ContDiffOn ℝ 1 extendedConstant (Ioi 1) ∧
    ¬ DifferentiableAt ℝ (deriv extendedConstant) 2 ∧
    ¬ ContDiffAt ℝ 2 extendedConstant 2 :=
  ⟨source_value_expansion, source_derivative_expansion,
    source_contDiffOn_extendedConstant, not_differentiableAt_deriv_extendedConstant,
    source_not_contDiffAt_two_extendedConstant⟩

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.source_lower_endpoint_expansions
#print axioms CF.P01.LowerEndpoint.contDiff_extendedConstant
