import CF.P01.LowerEndpointTrial
import CF.P01.LowerEndpointScale
import CF.P01.CurvatureFormula

/-!
# P01 A14: the endpoint derivative from the exact envelope identity

The logarithmic term and the phase term are estimated separately.  No
asymptotic remainder is differentiated.
-/

namespace CF.P01.LowerEndpoint

open Set Filter Asymptotics
open scoped Topology

theorem deriv_constant_eq_gap {ε : ℝ} (hε : 0 < ε) :
    deriv ContinuousBranch.constant (2 + ε) =
      Real.sin (gap ε) ^ (2 + ε) * Real.log (Real.sin (gap ε)) +
        (Real.pi / 2 - gap ε) * Real.sin (phase ε) := by
  have hs : Real.sin ((2 + ε) * ContinuousBranch.angle (2 + ε)) =
      Real.sin (phase ε) := by
    rw [phase, ContinuousBranch.delta, Real.sin_pi_sub]
  rw [Curvature.deriv_constant_eq_envelopePrime (by linarith : 2 < 2 + ε),
    Curvature.envelopePrime, cos_angle_eq_sin_gap, hs, angle_eq_half_pi_sub_gap]

theorem sin_rpow_gap_isBigO_sq :
    (fun ε : ℝ => Real.sin (gap ε) ^ (2 + ε)) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  refine (sin_rpow_mul_compact_isBigO_sq eventually_scale_mem_compact).congr'
    ?_ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [gap_eq_mul_scale hε.ne']

theorem logarithmic_envelope_term_isBigO :
    (fun ε : ℝ => Real.sin (gap ε) ^ (2 + ε) * Real.log (Real.sin (gap ε)))
      =O[𝓝[>] 0] (fun ε => ε ^ 2 * Real.log ε) :=
  sin_rpow_gap_isBigO_sq.mul log_sin_gap_isBigO_log

theorem phase_envelope_term_expansion :
    (fun ε : ℝ => (Real.pi / 2 - gap ε) * Real.sin (phase ε) -
      (Real.pi ^ 2 / 4) * ε) =O[𝓝[>] 0] (fun ε => ε ^ 2 * Real.log ε) := by
  have hm : (fun ε : ℝ => gap ε * Real.sin (phase ε))
      =O[𝓝[>] 0] (fun ε => ε ^ 2 * Real.log ε) :=
    ((gap_isBigO_id.mul sin_phase_isBigO_id).congr_right
      (fun ε => by ring)).trans (pow_isBigO_pow_mul_log 2)
  exact ((sin_phase_sub_half_pi_mul_isBigO.const_mul_left (Real.pi / 2)).sub hm).congr_left
    (fun ε => by ring)

theorem derivative_expansion_log :
    (fun ε : ℝ => deriv ContinuousBranch.constant (2 + ε) -
      (Real.pi ^ 2 / 4) * ε) =O[𝓝[>] 0] (fun ε => ε ^ 2 * Real.log ε) := by
  refine (logarithmic_envelope_term_isBigO.add phase_envelope_term_expansion).congr'
    ?_ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [deriv_constant_eq_gap hε]
  ring

/-- Source eq:smallpprime with its literal absolute-log remainder scale. -/
theorem source_derivative_expansion :
    (fun ε : ℝ => deriv ContinuousBranch.constant (2 + ε) -
      (Real.pi ^ 2 / 4) * ε) =O[𝓝[>] 0] (fun ε => ε ^ 2 * |Real.log ε|) := by
  exact derivative_expansion_log.norm_right.congr_right (fun ε => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε)])

/-- The right derivative has a nonzero first-order slope at the join. -/
theorem derivative_div_tendsto_half_pi_sq :
    Tendsto (fun ε : ℝ => deriv ContinuousBranch.constant (2 + ε) / ε)
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 4)) := by
  have hr : (fun ε : ℝ => deriv ContinuousBranch.constant (2 + ε) / ε -
      Real.pi ^ 2 / 4) =O[𝓝[>] 0] (fun ε => ε * Real.log ε) := by
    apply (derivative_expansion_log.mul
      (isBigO_refl (fun ε : ℝ => ε⁻¹) (𝓝[>] 0))).congr'
    · filter_upwards [epsilon_eventually_pos] with ε hε
      field_simp [hε.ne']
      <;> ring
    · filter_upwards [epsilon_eventually_pos] with ε hε
      field_simp [hε.ne']
      <;> ring
  have h0 := hr.trans_tendsto epsilon_mul_log_tendsto_zero
  have h := h0.add_const (Real.pi ^ 2 / 4)
  simp only [zero_add] at h
  exact h.congr' (Filter.Eventually.of_forall (fun ε => by dsimp; ring))

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.source_derivative_expansion
#print axioms CF.P01.LowerEndpoint.derivative_div_tendsto_half_pi_sq
