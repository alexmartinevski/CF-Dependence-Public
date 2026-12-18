import CF.P01.FourTermIncrementTransfer
import CF.P01.LargeParameterValue

namespace CF.P01.FourTermSharpExpansion
open Filter Asymptotics CF.P01.LargeParameter CF.P01.FourTermIncrement
open scoped Topology

theorem source_four_term_real :
    (fun p : ℝ => ContinuousBranch.constant p-fourTermPoly (Real.pi^2) (1/p))
      =O[atTop] (fun p => (1/p)^5) :=
  four_term_from_gain ContinuousBranch.constant value_gain_expansion

theorem source_four_term_nat :
    (fun d : ℕ => sharpScalarConstant d-fourTermPoly (Real.pi^2) (1/(d:ℝ)))
      =O[atTop] (fun d => (1/(d:ℝ))^5) := by
  have h := source_four_term_real.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  simp only [Function.comp_def,ContinuousBranch.constant_natCast hd]


theorem source_increment_real :
    (fun p : ℝ => ContinuousBranch.constant (p+1)-ContinuousBranch.constant p-
      (Real.pi^2/2*(1/p)^2-Real.pi^2*(Real.pi^2+6)/4*(1/p)^3))
      =O[atTop] (fun p => (1/p)^4) :=
  increment_from_expansion ContinuousBranch.constant source_four_term_real

theorem source_increment_nat :
    (fun d : ℕ => sharpScalarConstant (d+1)-sharpScalarConstant d-
      (Real.pi^2/2*(1/(d:ℝ))^2-Real.pi^2*(Real.pi^2+6)/4*(1/(d:ℝ))^3))
      =O[atTop] (fun d => (1/(d:ℝ))^4) := by
  have h := source_increment_real.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  dsimp only [Function.comp_def]
  rw [show (d:ℝ)+1 = ((d+1:ℕ):ℝ) by push_cast; ring,
    ContinuousBranch.constant_natCast (by omega : 2 ≤ d+1),ContinuousBranch.constant_natCast hd]

theorem source_four_term_asymptotics :
    ((fun d : ℕ => sharpScalarConstant d-fourTermPoly (Real.pi^2) (1/(d:ℝ)))
      =O[atTop] (fun d => (1/(d:ℝ))^5)) ∧
    ((fun d : ℕ => sharpScalarConstant (d+1)-sharpScalarConstant d-
      (Real.pi^2/2*(1/(d:ℝ))^2-Real.pi^2*(Real.pi^2+6)/4*(1/(d:ℝ))^3))
      =O[atTop] (fun d => (1/(d:ℝ))^4)) :=
  ⟨source_four_term_nat,source_increment_nat⟩

end CF.P01.FourTermSharpExpansion
#print axioms CF.P01.FourTermSharpExpansion.source_four_term_asymptotics
