import CF.P01.SmallArgumentRemainders
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# P01 A14: uniform logarithmic remainders at the lower endpoint

All estimates use the right filter at zero.  The scaled argument may be any
function eventually in the fixed positive compact interval; no continuity of
that choice is assumed.  The logarithmic singularity is separated explicitly
from the bounded compact factor.
-/

namespace CF.P01.LowerEndpoint

open Set Filter Asymptotics
open scoped Topology

theorem epsilon_tendsto_zero :
    Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem epsilon_eventually_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε :=
  self_mem_nhdsWithin

theorem epsilon_eventually_lt_one : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
  epsilon_tendsto_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))

theorem epsilon_mul_log_tendsto_zero :
    Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one, mul_comm] using
    (_root_.tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one)

theorem eventually_one_le_abs_log :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 1 ≤ |Real.log ε| := by
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with ε hε
  have h := neg_le_abs (Real.log ε)
  linarith

theorem pow_isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ => ε ^ n) =O[𝓝[>] 0] (fun ε => ε ^ m) := by
  apply IsBigO.of_bound 1
  filter_upwards [epsilon_eventually_pos, epsilon_eventually_lt_one] with ε hε hε1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.le _), one_mul] using
    pow_le_pow_of_le_one hε.le hε1.le hmn

theorem one_isBigO_log :
    (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] Real.log := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_one_le_abs_log] with ε hε
  simpa only [norm_one, one_mul, Real.norm_eq_abs] using hε

theorem log_isBigO_log_sq :
    Real.log =O[𝓝[>] 0] (fun ε : ℝ => (Real.log ε) ^ 2) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_one_le_abs_log] with ε hε
  simp only [Real.norm_eq_abs, abs_pow, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hε (abs_nonneg (Real.log ε))]

theorem pow_isBigO_pow_mul_log (n : ℕ) :
    (fun ε : ℝ => ε ^ n) =O[𝓝[>] 0] (fun ε => ε ^ n * Real.log ε) := by
  simpa only [mul_one] using
    (isBigO_refl (fun ε : ℝ => ε ^ n) (𝓝[>] 0)).mul one_isBigO_log

theorem pow_isBigO_pow_mul_log_sq (n : ℕ) :
    (fun ε : ℝ => ε ^ n) =O[𝓝[>] 0] (fun ε => ε ^ n * (Real.log ε) ^ 2) :=
  (pow_isBigO_pow_mul_log n).trans
    ((isBigO_refl (fun ε : ℝ => ε ^ n) (𝓝[>] 0)).mul log_isBigO_log_sq)

theorem pow_mul_log_isBigO_pow_mul_log_sq (n : ℕ) :
    (fun ε : ℝ => ε ^ n * Real.log ε) =O[𝓝[>] 0]
      (fun ε => ε ^ n * (Real.log ε) ^ 2) :=
  (isBigO_refl (fun ε : ℝ => ε ^ n) (𝓝[>] 0)).mul log_isBigO_log_sq

theorem compact_eventually_pos {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < u ε := by
  filter_upwards [hu] with ε hε
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.pi / 6) hε.1

theorem compact_isBigO_one {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    u =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
  apply IsBigO.of_bound (Real.pi / 2)
  filter_upwards [hu, compact_eventually_pos hu] with ε hε hε0
  simpa only [Real.norm_eq_abs, abs_of_pos hε0, abs_one, mul_one] using hε.2

theorem mul_compact_isBigO_id {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => ε * u ε) =O[𝓝[>] 0] (fun ε : ℝ => ε) := by
  simpa only [mul_one] using
    (isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).mul (compact_isBigO_one hu)

theorem mul_compact_tendsto_zero {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    Tendsto (fun ε => ε * u ε) (𝓝[>] 0) (𝓝 0) :=
  (mul_compact_isBigO_id hu).trans_tendsto epsilon_tendsto_zero

theorem mul_compact_tendsto_zero_right {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    Tendsto (fun ε => ε * u ε) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨mul_compact_tendsto_zero hu, ?_⟩
  filter_upwards [epsilon_eventually_pos, compact_eventually_pos hu] with ε hε huε
  exact mul_pos hε huε

theorem eventually_sin_mul_compact_pos {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Real.sin (ε * u ε) := by
  have hsmall := (mul_compact_tendsto_zero hu).eventually
    (Iio_mem_nhds Real.pi_pos)
  filter_upwards [epsilon_eventually_pos, compact_eventually_pos hu, hsmall]
    with ε hε huε hsmallε
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hε huε) hsmallε

theorem log_compact_isBigO_one {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.log (u ε)) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
  apply IsBigO.of_bound (|Real.log (Real.pi / 6)| + |Real.log (Real.pi / 2)|)
  filter_upwards [hu, compact_eventually_pos hu] with ε hε hε0
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < Real.pi / 6) hε.1
  have hr := Real.log_le_log hε0 hε.2
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log (Real.pi / 6)), abs_nonneg (Real.log (Real.pi / 2))]
  · linarith [le_abs_self (Real.log (Real.pi / 2)), abs_nonneg (Real.log (Real.pi / 6))]

/-- The logarithm is uniformly Lipschitz relative to the upper compact endpoint. -/
theorem log_compact_sub_half_pi_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.log (u ε) - Real.log (Real.pi / 2)) =O[𝓝[>] 0]
      (fun ε => u ε - Real.pi / 2) := by
  apply IsBigO.of_bound (6 / Real.pi)
  filter_upwards [hu, compact_eventually_pos hu] with ε hε hε0
  have ha : (0 : ℝ) < Real.pi / 2 := by positivity
  have hl := Real.log_le_log hε0 hε.2
  simp only [Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (sub_nonpos.mpr hε.2)]
  calc
    -(Real.log (u ε) - Real.log (Real.pi / 2)) =
        Real.log ((Real.pi / 2) / u ε) := by
      rw [Real.log_div ha.ne' hε0.ne']
      ring
    _ ≤ (Real.pi / 2) / u ε - 1 :=
      Real.log_le_sub_one_of_pos (div_pos ha hε0)
    _ = (Real.pi / 2 - u ε) / u ε := by field_simp <;> ring
    _ ≤ (Real.pi / 2 - u ε) / (Real.pi / 6) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hε.2) (by positivity) hε.1
    _ = (6 / Real.pi) * -(u ε - Real.pi / 2) := by field_simp; ring

/-- Cubic sine control remains quadratic after division by its nonzero argument. -/
theorem sin_div_sub_one_isBigO :
    (fun t : ℝ => Real.sin t / t - 1) =O[𝓝[>] 0] (fun t => t ^ 2) := by
  have h := (LargeParameter.sin_sub_id_isBigO.mono nhdsWithin_le_nhds).mul
    (isBigO_refl (fun t : ℝ => t⁻¹) (𝓝[>] 0))
  apply h.congr'
  · filter_upwards [epsilon_eventually_pos] with t ht
    field_simp [ht.ne']
  · filter_upwards [epsilon_eventually_pos] with t ht
    field_simp [ht.ne']

theorem sin_div_tendsto_one_right :
    Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[>] 0) (𝓝 1) := by
  have h := sin_div_sub_one_isBigO.trans_tendsto (by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using epsilon_tendsto_zero.pow 2)
  simpa only [sub_add_cancel, zero_add] using h.add_const 1

/-- The singular logs cancel with a genuine quadratic remainder. -/
theorem log_sin_sub_log_isBigO :
    (fun t : ℝ => Real.log (Real.sin t) - Real.log t) =O[𝓝[>] 0]
      (fun t => t ^ 2) := by
  have hlog : (fun t : ℝ => Real.log t) =O[𝓝 1] (fun t => t - 1) := by
    simpa only [Real.log_one, sub_zero] using
      (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).isBigO_sub
  have h := (hlog.comp_tendsto sin_div_tendsto_one_right).trans sin_div_sub_one_isBigO
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos,
    epsilon_tendsto_zero.eventually (Iio_mem_nhds Real.pi_pos)] with t ht htπ
  exact Real.log_div (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne' ht.ne'

theorem log_sin_mul_compact_sub_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.log (Real.sin (ε * u ε)) - (Real.log ε + Real.log (u ε)))
      =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  have h := (log_sin_sub_log_isBigO.comp_tendsto (mul_compact_tendsto_zero_right hu)).trans
    ((mul_compact_isBigO_id hu).pow 2)
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [epsilon_eventually_pos, compact_eventually_pos hu] with ε hε huε
  simp only [Function.comp_def, Real.log_mul hε.ne' huε.ne']

theorem log_sin_mul_compact_sub_log_isBigO_one {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.log (Real.sin (ε * u ε)) - Real.log ε) =O[𝓝[>] 0]
      (fun _ : ℝ => (1 : ℝ)) := by
  have hpow : (fun ε : ℝ => ε ^ 2) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
    simpa only [pow_zero] using (pow_isBigO_pow_of_le (by omega : 0 ≤ 2))
  exact (((log_sin_mul_compact_sub_isBigO hu).trans hpow).add
    (log_compact_isBigO_one hu)).congr_left (fun ε => by ring)

theorem log_sin_mul_compact_isBigO_log {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.log (Real.sin (ε * u ε))) =O[𝓝[>] 0] Real.log := by
  exact (((log_sin_mul_compact_sub_log_isBigO_one hu).trans one_isBigO_log).add
    (isBigO_refl Real.log (𝓝[>] 0))).congr_left (fun ε => by ring)

theorem epsilon_mul_log_sin_mul_compact_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => ε * Real.log (Real.sin (ε * u ε))) =O[𝓝[>] 0]
      (fun ε => ε * Real.log ε) :=
  (isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).mul (log_sin_mul_compact_isBigO_log hu)

theorem epsilon_mul_log_sin_mul_compact_tendsto_zero {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    Tendsto (fun ε => ε * Real.log (Real.sin (ε * u ε))) (𝓝[>] 0) (𝓝 0) :=
  (epsilon_mul_log_sin_mul_compact_isBigO hu).trans_tendsto epsilon_mul_log_tendsto_zero

theorem exp_sub_one_isBigO :
    (fun t : ℝ => Real.exp t - 1) =O[𝓝 0] (fun t => t) := by
  simpa only [Real.exp_zero, sub_zero] using (Real.hasDerivAt_exp 0).isBigO_sub

theorem exp_epsilon_log_sin_mul_compact_sub_one_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.exp (ε * Real.log (Real.sin (ε * u ε))) - 1) =O[𝓝[>] 0]
      (fun ε => ε * Real.log ε) :=
  (exp_sub_one_isBigO.comp_tendsto (epsilon_mul_log_sin_mul_compact_tendsto_zero hu)).trans
    (epsilon_mul_log_sin_mul_compact_isBigO hu)

theorem exp_epsilon_log_sin_mul_compact_remainder_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.exp (ε * Real.log (Real.sin (ε * u ε))) - 1 -
      ε * Real.log (Real.sin (ε * u ε))) =O[𝓝[>] 0]
      (fun ε => ε ^ 2 * (Real.log ε) ^ 2) := by
  have h := (LargeParameter.exp_sub_one_sub_id_isBigO.comp_tendsto
    (epsilon_mul_log_sin_mul_compact_tendsto_zero hu)).trans
      ((epsilon_mul_log_sin_mul_compact_isBigO hu).pow 2)
  exact h.congr_right (fun ε => by ring)

theorem exp_epsilon_log_sin_mul_compact_tendsto_one {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    Tendsto (fun ε => Real.exp (ε * Real.log (Real.sin (ε * u ε))))
      (𝓝[>] 0) (𝓝 1) := by
  simpa only [Real.exp_zero, Function.comp_def] using
    (Real.continuous_exp.tendsto 0).comp (epsilon_mul_log_sin_mul_compact_tendsto_zero hu)

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.log_sin_mul_compact_sub_isBigO
#print axioms CF.P01.LowerEndpoint.log_compact_sub_half_pi_isBigO
#print axioms CF.P01.LowerEndpoint.exp_epsilon_log_sin_mul_compact_remainder_isBigO
