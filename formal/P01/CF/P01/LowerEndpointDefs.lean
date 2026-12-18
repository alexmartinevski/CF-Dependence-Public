import CF.P01.ContinuousBranch
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# P01 A14: exact lower-endpoint coordinates and localization

The optimizer complement is scaled by the positive excess over two.  All
identities retain the original real-parameter branch.  The compact localization
is obtained directly from the two strict source inequalities for the phase.
-/

namespace CF.P01.LowerEndpoint

open Set Filter Asymptotics
open scoped Topology
open CF.P01.ContinuousBranch

noncomputable def gap (ε : ℝ) : ℝ := Real.pi / 2 - angle (2 + ε)
noncomputable def scale (ε : ℝ) : ℝ := gap ε / ε
noncomputable def phase (ε : ℝ) : ℝ := delta (2 + ε)

theorem gap_pos {ε : ℝ} (hε : 0 < ε) : 0 < gap ε := by
  exact sub_pos.mpr (angle_lt_half_pi (by linarith : 2 < 2 + ε))

theorem gap_lt_half_pi {ε : ℝ} (hε : 0 < ε) : gap ε < Real.pi / 2 := by
  unfold gap
  linarith [angle_pos (by linarith : 2 < 2 + ε)]

theorem scale_pos {ε : ℝ} (hε : 0 < ε) : 0 < scale ε :=
  div_pos (gap_pos hε) hε

theorem phase_pos {ε : ℝ} (hε : 0 < ε) : 0 < phase ε :=
  delta_pos (by linarith)

theorem phase_lt_gap {ε : ℝ} (hε : 0 < ε) : phase ε < gap ε :=
  delta_lt_complement (by linarith)

theorem phase_eq (ε : ℝ) :
    phase ε = (2 + ε) * gap ε - (Real.pi / 2) * ε := by
  unfold phase gap delta
  ring

theorem gap_eq_mul_scale {ε : ℝ} (hε : ε ≠ 0) : gap ε = ε * scale ε := by
  unfold scale
  field_simp

theorem angle_eq_half_pi_sub_gap (ε : ℝ) :
    angle (2 + ε) = Real.pi / 2 - gap ε := by
  unfold gap
  ring

theorem cos_angle_eq_sin_gap (ε : ℝ) :
    Real.cos (angle (2 + ε)) = Real.sin (gap ε) := by
  rw [gap, Real.sin_pi_div_two_sub]

theorem sin_angle_eq_cos_gap (ε : ℝ) :
    Real.sin (angle (2 + ε)) = Real.cos (gap ε) := by
  rw [gap, Real.cos_pi_div_two_sub]

theorem sin_gap_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.sin (gap ε) := by
  rw [← cos_angle_eq_sin_gap]
  have hp : 2 < 2 + ε := by linarith
  exact cos_pos_on_domain hp ⟨(angle_spec hp).1.1.le, (angle_spec hp).1.2.le⟩

theorem stationary_phase {ε : ℝ} (hε : 0 < ε) :
    Real.sin (phase ε) = Real.cos (gap ε) * Real.sin (gap ε) ^ (1 + ε) := by
  rw [phase, sin_delta (by linarith : 2 < 2 + ε),
    sin_angle_eq_cos_gap, cos_angle_eq_sin_gap]
  congr 2
  ring

theorem stationary_phase_exp {ε : ℝ} (hε : 0 < ε) :
    Real.sin (phase ε) = Real.cos (gap ε) * Real.sin (gap ε) *
      Real.exp (ε * Real.log (Real.sin (gap ε))) := by
  rw [stationary_phase hε, Real.rpow_add (sin_gap_pos hε), Real.rpow_one,
    Real.rpow_def_of_pos (sin_gap_pos hε)]
  rw [mul_comm (Real.log (Real.sin (gap ε))) ε]
  ring

theorem scale_lower {ε : ℝ} (hε : 0 < ε) :
    (Real.pi / 2) / (2 + ε) < scale ε := by
  have hd := phase_pos hε
  rw [phase_eq] at hd
  exact (div_lt_div_iff₀ (by linarith : 0 < 2 + ε) hε).2 (by nlinarith)

theorem scale_upper {ε : ℝ} (hε : 0 < ε) :
    scale ε < (Real.pi / 2) / (1 + ε) := by
  have hd := phase_lt_gap hε
  rw [phase_eq] at hd
  exact (div_lt_div_iff₀ hε (by linarith : 0 < 1 + ε)).2 (by nlinarith)

theorem scale_le_half_pi {ε : ℝ} (hε : 0 < ε) : scale ε ≤ Real.pi / 2 := by
  exact (scale_upper hε).le.trans
    (div_le_self (by positivity : 0 ≤ Real.pi / 2) (by linarith))

theorem scale_mem_compact {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    scale ε ∈ Icc (Real.pi / 6) (Real.pi / 2) := by
  refine ⟨?_, scale_le_half_pi hε⟩
  calc
    Real.pi / 6 = (Real.pi / 2) / 3 := by ring
    _ ≤ (Real.pi / 2) / (2 + ε) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ ≤ scale ε := (scale_lower hε).le

theorem eventually_scale_mem_compact :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, scale ε ∈ Icc (Real.pi / 6) (Real.pi / 2) := by
  have hnear0 : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 :=
    Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    hnear0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hnear] with ε hε hε1
  exact scale_mem_compact hε hε1.le

theorem gap_le_half_pi_mul {ε : ℝ} (hε : 0 < ε) :
    gap ε ≤ (Real.pi / 2) * ε := by
  rw [gap_eq_mul_scale hε.ne']
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (scale_le_half_pi hε) hε.le

theorem gap_isBigO_id : gap =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
  apply IsBigO.of_bound (Real.pi / 2)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gap_pos hε), abs_of_pos hε]
  exact gap_le_half_pi_mul hε

theorem phase_isBigO_id : phase =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
  apply IsBigO.of_bound (Real.pi / 2)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (phase_pos hε), abs_of_pos hε]
  exact (phase_lt_gap hε).le.trans (gap_le_half_pi_mul hε)

theorem gap_tendsto_zero : Tendsto gap (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  gap_isBigO_id.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem phase_tendsto_zero : Tendsto phase (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  phase_isBigO_id.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.eventually_scale_mem_compact
#print axioms CF.P01.LowerEndpoint.stationary_phase_exp
