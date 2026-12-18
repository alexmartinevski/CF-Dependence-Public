import CF.P01.LowerEndpointDefs
import CF.P01.LowerEndpointLog

/-!
# P01 A14: logarithmic optimizer scale

The stationarity equation is used before division by the small excess.  Cubic
sine remainders and the first exponential increment first control phase-gap;
an exact affine identity then gives the required scaled optimizer remainder.
-/

namespace CF.P01.LowerEndpoint

open Set Filter Asymptotics
open scoped Topology

theorem log_sin_gap_isBigO_log :
    (fun ε => Real.log (Real.sin (gap ε))) =O[𝓝[>] (0 : ℝ)] Real.log := by
  apply (log_sin_mul_compact_isBigO_log eventually_scale_mem_compact).congr'
    ?_ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [gap_eq_mul_scale hε.ne']

theorem epsilon_mul_log_sin_gap_tendsto_zero :
    Tendsto (fun ε => ε * Real.log (Real.sin (gap ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply (epsilon_mul_log_sin_mul_compact_tendsto_zero
    eventually_scale_mem_compact).congr'
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [gap_eq_mul_scale hε.ne']

theorem exp_epsilon_log_sin_gap_sub_one_isBigO :
    (fun ε => Real.exp (ε * Real.log (Real.sin (gap ε))) - 1)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε * Real.log ε) := by
  apply (exp_epsilon_log_sin_mul_compact_sub_one_isBigO
    eventually_scale_mem_compact).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [gap_eq_mul_scale hε.ne']

theorem exp_epsilon_log_sin_gap_tendsto_one :
    Tendsto (fun ε => Real.exp (ε * Real.log (Real.sin (gap ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    epsilon_mul_log_sin_gap_tendsto_zero
  simpa only [Real.exp_zero, Function.comp_def] using h

theorem exp_epsilon_log_sin_gap_isBigO_one :
    (fun ε => Real.exp (ε * Real.log (Real.sin (gap ε))))
      =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
  isBigO_const_of_tendsto exp_epsilon_log_sin_gap_tendsto_one (by norm_num)

theorem sin_gap_sub_gap_isBigO :
    (fun ε => Real.sin (gap ε) - gap ε) =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 3) :=
  (LargeParameter.sin_sub_id_isBigO.comp_tendsto gap_tendsto_zero).trans
    (gap_isBigO_id.pow 3)

theorem sin_phase_sub_phase_isBigO :
    (fun ε => Real.sin (phase ε) - phase ε) =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 3) :=
  (LargeParameter.sin_sub_id_isBigO.comp_tendsto phase_tendsto_zero).trans
    (phase_isBigO_id.pow 3)

theorem sin_gap_isBigO_id :
    (fun ε => Real.sin (gap ε)) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
  have hsmall : (fun ε => Real.sin (gap ε) - gap ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa only [pow_one] using
      sin_gap_sub_gap_isBigO.trans (pow_isBigO_pow_of_le (by omega : 1 ≤ 3))
  exact (hsmall.add gap_isBigO_id).congr_left (fun ε => by ring)

theorem sin_phase_isBigO_id :
    (fun ε => Real.sin (phase ε)) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
  have hsmall : (fun ε => Real.sin (phase ε) - phase ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa only [pow_one] using
      sin_phase_sub_phase_isBigO.trans (pow_isBigO_pow_of_le (by omega : 1 ≤ 3))
  exact (hsmall.add phase_isBigO_id).congr_left (fun ε => by ring)

theorem cos_gap_mul_sin_gap_sub_gap_isBigO :
    (fun ε => Real.cos (gap ε) * Real.sin (gap ε) - gap ε)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 3) := by
  have ht : Tendsto (fun ε => 2 * gap ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using gap_tendsto_zero.const_mul 2
  have h := ((LargeParameter.sin_sub_id_isBigO.comp_tendsto ht).trans
    ((gap_isBigO_id.const_mul_left 2).pow 3)).const_mul_left (1 / 2 : ℝ)
  exact h.congr_left (fun ε => by
    dsimp only [Function.comp_def]
    rw [Real.sin_two_mul]
    ring)

theorem phase_sub_gap_isBigO :
    (fun ε => phase ε - gap ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 2 * Real.log ε) := by
  have hsmall : (fun ε : ℝ => ε ^ 3) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 2 * Real.log ε) :=
    (pow_isBigO_pow_of_le (by omega : 2 ≤ 3)).trans (pow_isBigO_pow_mul_log 2)
  have hprod :
      (fun ε => (Real.cos (gap ε) * Real.sin (gap ε) - gap ε) *
        Real.exp (ε * Real.log (Real.sin (gap ε))))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 3) := by
    simpa only [mul_one] using
      cos_gap_mul_sin_gap_sub_gap_isBigO.mul exp_epsilon_log_sin_gap_isBigO_one
  have hinc :
      (fun ε => gap ε * (Real.exp (ε * Real.log (Real.sin (gap ε))) - 1))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 2 * Real.log ε) :=
    (gap_isBigO_id.mul exp_epsilon_log_sin_gap_sub_one_isBigO).congr_right
      (fun ε => by ring)
  have h := ((sin_phase_sub_phase_isBigO.neg_left.add hprod).trans hsmall).add hinc
  apply h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [stationary_phase_exp hε]
  ring

theorem scale_sub_half_pi_isBigO :
    (fun ε => scale ε - Real.pi / 2) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε * Real.log ε) := by
  have hquot :
      (fun ε => (phase ε - gap ε) / ε) =O[𝓝[>] (0 : ℝ)]
        (fun ε => ε * Real.log ε) := by
    apply (phase_sub_gap_isBigO.mul
      (isBigO_refl (fun ε : ℝ => ε⁻¹) (𝓝[>] 0))).congr'
      (Eventually.of_forall (fun ε => by simp only [div_eq_mul_inv])) ?_
    filter_upwards [epsilon_eventually_pos] with ε hε
    field_simp [hε.ne']
    <;> ring
  have hgap : gap =O[𝓝[>] (0 : ℝ)] (fun ε => ε * Real.log ε) := by
    have hidlog : (fun ε : ℝ => ε) =O[𝓝[>] (0 : ℝ)]
        (fun ε => ε * Real.log ε) := by
      simpa only [pow_one] using pow_isBigO_pow_mul_log 1
    exact gap_isBigO_id.trans hidlog
  apply (hquot.sub hgap).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos] with ε hε
  unfold scale
  rw [phase_eq]
  field_simp [hε.ne']
  <;> ring

theorem scale_sub_half_pi_isBigO_abs_log :
    (fun ε => scale ε - Real.pi / 2) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε * |Real.log ε|) := by
  apply scale_sub_half_pi_isBigO.norm_right.congr' Filter.EventuallyEq.rfl ?_
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]

theorem scale_tendsto_half_pi :
    Tendsto scale (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have hsub := scale_sub_half_pi_isBigO.trans_tendsto epsilon_mul_log_tendsto_zero
  have h := hsub.add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.pi / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)))
  simpa only [sub_add_cancel, zero_add] using h

theorem gap_sub_half_pi_mul_isBigO :
    (fun ε => gap ε - (Real.pi / 2) * ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 2 * Real.log ε) := by
  apply ((isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).mul
    scale_sub_half_pi_isBigO).congr' ?_ (Eventually.of_forall (fun ε => by ring))
  filter_upwards [epsilon_eventually_pos] with ε hε
  rw [gap_eq_mul_scale hε.ne']
  ring

theorem phase_sub_half_pi_mul_isBigO :
    (fun ε => phase ε - (Real.pi / 2) * ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 2 * Real.log ε) :=
  (phase_sub_gap_isBigO.add gap_sub_half_pi_mul_isBigO).congr_left (fun ε => by ring)

theorem sin_phase_sub_half_pi_mul_isBigO :
    (fun ε => Real.sin (phase ε) - (Real.pi / 2) * ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 2 * Real.log ε) := by
  have hsmall : (fun ε : ℝ => ε ^ 3) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 2 * Real.log ε) :=
    (pow_isBigO_pow_of_le (by omega : 2 ≤ 3)).trans (pow_isBigO_pow_mul_log 2)
  exact ((sin_phase_sub_phase_isBigO.trans hsmall).add phase_sub_half_pi_mul_isBigO).congr_left
    (fun ε => by ring)

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.scale_sub_half_pi_isBigO
#print axioms CF.P01.LowerEndpoint.phase_sub_half_pi_mul_isBigO
