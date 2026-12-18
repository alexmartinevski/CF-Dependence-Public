import CF.P01.LowerEndpointLog

/-!
# P01 A14: uniform lower-endpoint trial expansion

The moving trial scale may be any function eventually in the fixed positive
compact interval.  No continuity of its choice is required.  The real power is
expanded through an exponential and the cosine through its quartic remainder.
-/

namespace CF.P01.LowerEndpoint

open Set Filter Asymptotics
open scoped Topology

noncomputable def trialPhase (ε u : ℝ) : ℝ :=
  (2 + ε) * (ε * u) - (Real.pi / 2) * ε

noncomputable def quadratic (u : ℝ) : ℝ :=
  u ^ 2 - (2 * u - Real.pi / 2) ^ 2 / 2

noncomputable def cubic (ε u : ℝ) : ℝ :=
  u ^ 2 * (Real.log ε + Real.log u) - u * (2 * u - Real.pi / 2)

theorem quadratic_eq_square (u : ℝ) :
    quadratic u = Real.pi ^ 2 / 8 - (u - Real.pi / 2) ^ 2 := by
  unfold quadratic
  ring

theorem trial_value_eq (ε u : ℝ) :
    ContinuousBranch.value (2 + ε) (Real.pi / 2 - ε * u) =
      Real.sin (ε * u) ^ (2 + ε) + Real.cos (trialPhase ε u) := by
  unfold ContinuousBranch.value
  rw [Real.cos_pi_div_two_sub,
    show (2 + ε) * (Real.pi / 2 - ε * u) = Real.pi - trialPhase ε u by
      unfold trialPhase; ring,
    Real.cos_pi_sub]
  ring

theorem sin_mul_compact_sub_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.sin (ε * u ε) - ε * u ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 3) :=
  (LargeParameter.sin_sub_id_isBigO.comp_tendsto
    (mul_compact_tendsto_zero hu)).trans ((mul_compact_isBigO_id hu).pow 3)

theorem sin_mul_compact_isBigO_id {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.sin (ε * u ε)) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
  have h31 : (fun ε : ℝ => ε ^ 3) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
    simpa only [pow_one] using pow_isBigO_pow_of_le (by omega : 1 ≤ 3)
  exact (((sin_mul_compact_sub_isBigO hu).trans h31).add
    (mul_compact_isBigO_id hu)).congr_left (fun ε => by ring)

theorem sin_mul_compact_sq_sub_isBigO {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.sin (ε * u ε) ^ 2 - (ε * u ε) ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4) := by
  exact ((sin_mul_compact_sub_isBigO hu).mul
    ((sin_mul_compact_isBigO_id hu).add (mul_compact_isBigO_id hu))).congr
      (fun ε => by ring) (fun ε => by ring)

theorem exp_epsilon_log_sin_mul_compact_isBigO_one {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.exp (ε * Real.log (Real.sin (ε * u ε))))
      =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) := by
  exact ((Real.continuous_exp.tendsto 0).comp
    (epsilon_mul_log_sin_mul_compact_tendsto_zero hu)).isBigO_one ℝ

/-- Exact analytic expansion of the real power, uniform in the compact scale. -/
theorem sin_rpow_mul_compact_expansion {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.sin (ε * u ε) ^ (2 + ε) -
      (ε ^ 2 * u ε ^ 2 + ε ^ 3 * u ε ^ 2 * (Real.log ε + Real.log (u ε))))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
  have h₁ : (fun ε => (Real.sin (ε * u ε) ^ 2 - (ε * u ε) ^ 2) *
      Real.exp (ε * Real.log (Real.sin (ε * u ε))))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
    have h := (sin_mul_compact_sq_sub_isBigO hu).mul
      (exp_epsilon_log_sin_mul_compact_isBigO_one hu)
    exact (h.congr_right (fun ε => by ring)).trans (pow_isBigO_pow_mul_log_sq 4)
  have h₂ : (fun ε => (ε * u ε) ^ 2 *
      (Real.exp (ε * Real.log (Real.sin (ε * u ε))) - 1 -
        ε * Real.log (Real.sin (ε * u ε))))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) :=
    (((mul_compact_isBigO_id hu).pow 2).mul
      (exp_epsilon_log_sin_mul_compact_remainder_isBigO hu)).congr_right
        (fun ε => by ring)
  have h₃ : (fun ε => ε * (ε * u ε) ^ 2 *
      (Real.log (Real.sin (ε * u ε)) - (Real.log ε + Real.log (u ε))))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
    have h := ((isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).mul
      ((mul_compact_isBigO_id hu).pow 2)).mul (log_sin_mul_compact_sub_isBigO hu)
    have h5 : (fun ε => ε * (ε * u ε) ^ 2 *
        (Real.log (Real.sin (ε * u ε)) - (Real.log ε + Real.log (u ε))))
        =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 5) :=
      h.congr_right (fun ε => by ring)
    exact (h5.trans (pow_isBigO_pow_of_le (by omega : 4 ≤ 5))).trans
      (pow_isBigO_pow_mul_log_sq 4)
  refine ((h₁.add h₂).add h₃).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_sin_mul_compact_pos hu] with ε hs
  rw [Real.rpow_add hs, Real.rpow_two, Real.rpow_def_of_pos hs]
  rw [mul_comm (Real.log (Real.sin (ε * u ε))) ε]
  ring

theorem sin_rpow_mul_compact_isBigO_sq {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.sin (ε * u ε) ^ (2 + ε)) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 2) := by
  have h := ((sin_mul_compact_isBigO_id hu).pow 2).mul
    (exp_epsilon_log_sin_mul_compact_isBigO_one hu)
  refine h.congr' ?_ (Filter.Eventually.of_forall (fun ε => by ring))
  filter_upwards [eventually_sin_mul_compact_pos hu] with ε hs
  rw [Real.rpow_add hs, Real.rpow_two, Real.rpow_def_of_pos hs]
  rw [mul_comm (Real.log (Real.sin (ε * u ε))) ε]

theorem trialPhase_isBigO_id {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => trialPhase ε (u ε)) =O[𝓝[>] (0 : ℝ)] (fun ε => ε) := by
  have hp : (fun ε : ℝ => 2 + ε) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    (epsilon_tendsto_zero.const_add 2).isBigO_one ℝ
  have hm : (fun ε => (2 + ε) * (ε * u ε)) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε) := by
    simpa only [one_mul] using hp.mul (mul_compact_isBigO_id hu)
  exact (hm.sub
    (isBigO_const_mul_self (Real.pi / 2) (fun ε : ℝ => ε) (𝓝[>] 0))).congr_left
      (fun ε => by rfl)

theorem cos_trialPhase_expansion {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => Real.cos (trialPhase ε (u ε)) -
      (1 - ε ^ 2 * (2 * u ε - Real.pi / 2) ^ 2 / 2 -
        ε ^ 3 * u ε * (2 * u ε - Real.pi / 2)))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4) := by
  have ht := (trialPhase_isBigO_id hu).trans_tendsto epsilon_tendsto_zero
  have hc := (LargeParameter.cos_sub_quadratic_isBigO.comp_tendsto ht).trans
    ((trialPhase_isBigO_id hu).pow 4)
  have he : (fun ε => ε ^ 4 * u ε ^ 2 / 2) =O[𝓝[>] (0 : ℝ)]
      (fun ε => ε ^ 4) := by
    have h := ((isBigO_refl (fun ε : ℝ => ε ^ 4) (𝓝[>] 0)).mul
      ((compact_isBigO_one hu).pow 2)).const_mul_left (1 / 2)
    exact h.congr (fun ε => by ring) (fun ε => by ring)
  exact (hc.sub he).congr_left (fun ε => by
    dsimp [Function.comp_def, trialPhase]
    ring)

/-- The complete trial expansion before the stationary scale is substituted. -/
theorem trial_value_expansion {u : ℝ → ℝ}
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ε ∈ Icc (Real.pi / 6) (Real.pi / 2)) :
    (fun ε => ContinuousBranch.value (2 + ε) (Real.pi / 2 - ε * u ε) -
      (1 + ε ^ 2 * quadratic (u ε) + ε ^ 3 * cubic ε (u ε)))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ 4 * (Real.log ε) ^ 2) := by
  have hc := (cos_trialPhase_expansion hu).trans (pow_isBigO_pow_mul_log_sq 4)
  exact ((sin_rpow_mul_compact_expansion hu).add hc).congr_left (fun ε => by
    rw [trial_value_eq]
    dsimp [quadratic, cubic]
    ring)

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.sin_rpow_mul_compact_expansion
#print axioms CF.P01.LowerEndpoint.trial_value_expansion
