import CF.P01.LowerEndpointTrial
import CF.P01.LowerEndpointScale

/-!
# P01 A14: the exact cubic logarithmic endpoint value

The quadratic trial coefficient has a stationary square at pi/2.  Consequently
the first logarithmic localization of the optimizer preserves the fourth-order
remainder, without requiring a finer expansion of the optimizer itself.
-/

namespace CF.P01.LowerEndpoint

open Set Filter Asymptotics
open scoped Topology

theorem cubic_sub_at_half_pi_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2))
    (hs : (fun ε => u ε - Real.pi / 2) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε * Real.log ε)) :
    (fun ε => cubic ε (u ε) - cubic ε (Real.pi / 2)) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε * (Real.log ε) ^ 2) := by
  have ha : (fun _ : ℝ => Real.pi / 2) =O[𝓝[>] 0] (fun _ => (1 : ℝ)) :=
    isBigO_const_const _ one_ne_zero _
  have hsq : (fun ε => u ε ^ 2 - (Real.pi / 2) ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε * Real.log ε) :=
    (hs.mul ((compact_isBigO_one hu).add ha)).congr
      (fun ε => by ring) (fun ε => by ring)
  have hl : (fun ε => Real.log ε + Real.log (u ε)) =O[𝓝[>] (0 : ℝ)] Real.log :=
    (isBigO_refl Real.log (𝓝[>] 0)).add
      ((log_compact_isBigO_one hu).trans one_isBigO_log)
  have h₁ : (fun ε => (u ε ^ 2 - (Real.pi / 2) ^ 2) *
      (Real.log ε + Real.log (u ε))) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε * (Real.log ε) ^ 2) :=
    (hsq.mul hl).congr_right (fun ε => by ring)
  have hlog2 : (fun ε : ℝ => ε * Real.log ε) =O[𝓝[>] 0]
      (fun ε => ε * (Real.log ε) ^ 2) :=
    (isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).mul log_isBigO_log_sq
  have h₂ := (((log_compact_sub_half_pi_isBigO hu).trans hs).const_mul_left
    ((Real.pi / 2) ^ 2)).trans hlog2
  have hu2 : (fun ε => 2 * u ε + Real.pi / 2) =O[𝓝[>] (0 : ℝ)]
      (fun _ => (1 : ℝ)) := ((compact_isBigO_one hu).const_mul_left 2).add ha
  have h₃ : (fun ε => (u ε - Real.pi / 2) * (2 * u ε + Real.pi / 2))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε * (Real.log ε) ^ 2) :=
    ((hs.mul hu2).congr_right (fun ε => by ring)).trans hlog2
  exact ((h₁.add h₂).sub h₃).congr_left (fun ε => by
    dsimp [cubic]
    ring)

/-- Source eq:smallp, with the exact natural coefficients and remainder. -/
theorem source_value_expansion :
    (fun ε : ℝ => ContinuousBranch.constant (2 + ε) -
      (1 + (Real.pi ^ 2 / 8) * ε ^ 2 + (Real.pi ^ 2 / 4) * ε ^ 3 *
        (Real.log ε + Real.log (Real.pi / 2) - 1)))
      =O[𝓝[>] 0] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
  have hbase : (fun ε => ContinuousBranch.constant (2 + ε) -
      (1 + ε ^ 2 * quadratic (scale ε) + ε ^ 3 * cubic ε (scale ε)))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
    refine (trial_value_expansion eventually_scale_mem_compact).congr'
      ?_ Filter.EventuallyEq.rfl
    filter_upwards [epsilon_eventually_pos] with ε hε
    rw [ContinuousBranch.constant, angle_eq_half_pi_sub_gap, gap_eq_mul_scale hε.ne']
  have hquad : (fun ε => ε ^ 2 * quadratic (scale ε) - (Real.pi ^ 2 / 8) * ε ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
    have h := ((isBigO_refl (fun ε : ℝ => ε ^ 2) (𝓝[>] 0)).mul
      (scale_sub_half_pi_isBigO.pow 2)).neg_left
    exact h.congr (fun ε => by rw [quadratic_eq_square]; ring) (fun ε => by ring)
  have hcubic : (fun ε => ε ^ 3 * cubic ε (scale ε) -
      (Real.pi ^ 2 / 4) * ε ^ 3 * (Real.log ε + Real.log (Real.pi / 2) - 1))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
    have h := (isBigO_refl (fun ε : ℝ => ε ^ 3) (𝓝[>] 0)).mul
      (cubic_sub_at_half_pi_isBigO eventually_scale_mem_compact scale_sub_half_pi_isBigO)
    exact h.congr (fun ε => by dsimp [cubic]; ring) (fun ε => by ring)
  exact ((hbase.add hquad).add hcubic).congr_left (fun ε => by ring)

/-- The endpoint value expansion gives the right first slope of the extension. -/
theorem value_slope_tendsto_zero :
    Tendsto (fun ε : ℝ => (ContinuousBranch.constant (2 + ε) - 1) / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hr : (fun ε : ℝ => (ContinuousBranch.constant (2 + ε) -
      (1 + (Real.pi ^ 2 / 8) * ε ^ 2 + (Real.pi ^ 2 / 4) * ε ^ 3 *
        (Real.log ε + Real.log (Real.pi / 2) - 1))) / ε)
      =O[𝓝[>] 0] (fun ε => ε * (ε * Real.log ε) ^ 2) := by
    refine (source_value_expansion.mul
      (isBigO_refl (fun ε : ℝ => ε⁻¹) (𝓝[>] 0))).congr'
      (Filter.Eventually.of_forall (fun ε => by simp only [div_eq_mul_inv])) ?_
    filter_upwards [epsilon_eventually_pos] with ε hε
    field_simp [hε.ne']
    <;> ring
  have hr0 := hr.trans_tendsto (by
    simpa using epsilon_tendsto_zero.mul (epsilon_mul_log_tendsto_zero.pow 2))
  have hm : Tendsto (fun ε : ℝ => (Real.pi ^ 2 / 8) * ε +
      (Real.pi ^ 2 / 4) * (ε * (ε * Real.log ε) +
        (Real.log (Real.pi / 2) - 1) * ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (epsilon_tendsto_zero.const_mul (Real.pi ^ 2 / 8)).add
      (((epsilon_tendsto_zero.mul epsilon_mul_log_tendsto_zero).add
        ((epsilon_tendsto_zero.pow 2).const_mul (Real.log (Real.pi / 2) - 1))).const_mul
          (Real.pi ^ 2 / 4))
  have hsum := hr0.add hm
  simp only [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [epsilon_eventually_pos] with ε hε
  field_simp [hε.ne']
  <;> ring

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.source_value_expansion
#print axioms CF.P01.LowerEndpoint.value_slope_tendsto_zero
