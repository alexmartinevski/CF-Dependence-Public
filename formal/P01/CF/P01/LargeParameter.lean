import CF.P01.LargeParameterValue

/-!
# P01 A13: the three source expansions at positive infinity

All three assertions concern the original real optimizer branch. The lower
endpoint at p = 2 belongs to a separate later development.
-/

namespace CF.P01.LargeParameter

open Filter Asymptotics
open CF.P01.ContinuousBranch

theorem source_large_parameter_expansions :
    ((fun p : ℝ => angle p -
        (Real.pi / (p + 1) + Real.pi ^ 3 / (2 * p ^ 3)))
      =O[atTop] (fun p => (1 / p) ^ 4)) ∧
    ((fun p : ℝ => constant p -
        (Real.cos (Real.pi / (p + 1)) +
          Real.rpow (Real.cos (Real.pi / (p + 1))) p + Real.pi ^ 6 / (8 * p ^ 4)))
      =O[atTop] (fun p => (1 / p) ^ 5)) ∧
    ((fun p : ℝ => constant p - (2 - Real.pi ^ 2 / (2 * p)))
      =O[atTop] (fun p => (1 / p) ^ 2)) :=
  ⟨source_angle_expansion, source_value_gain_expansion, source_constant_expansion⟩

end CF.P01.LargeParameter

#print axioms CF.P01.LargeParameter.source_large_parameter_expansions
