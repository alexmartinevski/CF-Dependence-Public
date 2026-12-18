import CF.P01.GammaFrequency
import CF.P01.GammaEscape
import CF.P01.GammaMeasure
import CF.P01.LowerEndpoint

/-!
# P01 A15: the complete source Gamma-distance proposition

Both exact supremum branches, all maximizing frequencies, escape to infinity,
the branch continuous from zero and the actual Gamma characteristic function
are assembled without additional assumptions.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace CF.P01.GammaDistance

theorem supremum_eq_one_of_small {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    supremum α = 1 := by
  exact sSup_range_eq_of_limit
    (fun t => (distance_lt_one_of_small hα hα1 t).le)
    (distance_tendsto_one_atTop hα)

theorem supremum_eq_constant {α : ℝ} (hα : 1 < α) :
    supremum α = ContinuousBranch.constant (α + 1) := by
  exact sSup_range_eq_of_attained (fun t => distance_le_constant hα t)
    (distance_tan_angle_eq_constant hα)

theorem supremum_eq_extendedConstant {α : ℝ} (hα : 0 < α) :
    supremum α = LowerEndpoint.extendedConstant (α + 1) := by
  by_cases hα1 : α ≤ 1
  · rw [supremum_eq_one_of_small hα hα1,
      LowerEndpoint.extendedConstant_eq_of_le (by linarith)]
  · have hlarge : 1 < α := lt_of_not_ge hα1
    rw [supremum_eq_constant hlarge,
      LowerEndpoint.extendedConstant_eq_of_gt (by linarith)]

theorem distance_tendsto_one_iff_abs_tendsto_atTop
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ} :
    Tendsto (fun i => distance α (u i)) l (𝓝 1) ↔
      Tendsto (fun i => |u i|) l atTop := by
  constructor
  · exact abs_tendsto_atTop_of_tendsto_unattained (distance_continuous α)
      (fun t => distance_lt_one_of_small hα hα1 t)
  · exact distance_tendsto_one_of_abs_tendsto_atTop hα

theorem distance_eq_supremum_iff {α : ℝ} (hα : 1 < α) (t : ℝ) :
    distance α t = supremum α ↔
      t = Real.tan (ContinuousBranch.angle (α + 1)) ∨
      t = -Real.tan (ContinuousBranch.angle (α + 1)) := by
  rw [supremum_eq_constant hα]
  exact distance_eq_constant_iff hα t

theorem distance_lt_supremum_of_small {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (t : ℝ) : distance α t < supremum α := by
  rw [supremum_eq_one_of_small hα hα1]
  exact distance_lt_one_of_small hα hα1 t

theorem supremum_charFun_distance_eq {α : ℝ} (hα : 0 < α) :
    sSup (Set.range (fun t : ℝ =>
      ‖charFun (Measure.dirac (0 : ℝ)) t -
        charFun (ProbabilityTheory.gammaMeasure α 1) t‖)) = supremum α := by
  simp only [charFun_distance_eq hα, supremum]

theorem supremum_charFun_distance_eq_extendedConstant {α : ℝ} (hα : 0 < α) :
    sSup (Set.range (fun t : ℝ =>
      ‖charFun (Measure.dirac (0 : ℝ)) t -
        charFun (ProbabilityTheory.gammaMeasure α 1) t‖)) =
      LowerEndpoint.extendedConstant (α + 1) := by
  rw [supremum_charFun_distance_eq hα, supremum_eq_extendedConstant hα]

end CF.P01.GammaDistance

namespace CF.P01

theorem source_gamma_distance {α : ℝ} (hα : 0 < α) :
    Continuous (GammaDistance.kernel α) ∧
    GammaDistance.kernel α 0 = 1 ∧
    IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α 1) ∧
    (∀ t, charFun (ProbabilityTheory.gammaMeasure α 1) t = GammaDistance.kernel α t) ∧
    GammaDistance.supremum α = LowerEndpoint.extendedConstant (α + 1) ∧
    sSup (Set.range (fun t : ℝ =>
      ‖charFun (Measure.dirac (0 : ℝ)) t -
        charFun (ProbabilityTheory.gammaMeasure α 1) t‖)) =
      LowerEndpoint.extendedConstant (α + 1) ∧
    (α ≤ 1 → GammaDistance.supremum α = 1 ∧
      (∀ t, GammaDistance.distance α t < 1) ∧
      (∀ u : ℕ → ℝ,
        Tendsto (fun n => GammaDistance.distance α (u n)) atTop (𝓝 1) ↔
          Tendsto (fun n => |u n|) atTop atTop)) ∧
    (1 < α → GammaDistance.supremum α = ContinuousBranch.constant (α + 1) ∧
      ∀ t, GammaDistance.distance α t = GammaDistance.supremum α ↔
        t = Real.tan (ContinuousBranch.angle (α + 1)) ∨
        t = -Real.tan (ContinuousBranch.angle (α + 1))) := by
  refine ⟨GammaDistance.kernel_continuous α, GammaDistance.kernel_zero α,
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (by norm_num),
    GammaDistance.charFun_gammaMeasure_unit hα,
    GammaDistance.supremum_eq_extendedConstant hα,
    GammaDistance.supremum_charFun_distance_eq_extendedConstant hα, ?_, ?_⟩
  · intro hα1
    exact ⟨GammaDistance.supremum_eq_one_of_small hα hα1,
      GammaDistance.distance_lt_one_of_small hα hα1,
      fun _ => GammaDistance.distance_tendsto_one_iff_abs_tendsto_atTop hα hα1⟩
  · intro hlarge
    exact ⟨GammaDistance.supremum_eq_constant hlarge,
      GammaDistance.distance_eq_supremum_iff hlarge⟩

#print axioms source_gamma_distance

end CF.P01
