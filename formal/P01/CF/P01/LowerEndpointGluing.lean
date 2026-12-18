import CF.P01.ContinuousBranch
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.LeftRight

/-!
# P01 A14: analytic gluing at a constant left branch

The general lemmas glue a function to a constant on the left using its actual
right difference quotient and derivative limits.  The P01 extension is a new
object: the accepted `ContinuousBranch.constant` is not redefined.
-/

namespace CF.P01.LowerEndpoint

open Set Filter
open scoped Topology

/-- A separately defined constant extension to the left of an endpoint. -/
noncomputable def extendRight (f : ℝ → ℝ) (b c : ℝ) (p : ℝ) : ℝ :=
  if b < p then f p else c

@[simp] theorem extendRight_at_endpoint (f : ℝ → ℝ) (b c : ℝ) :
    extendRight f b c b = c := by
  simp [extendRight]

theorem extendRight_eq_of_gt (f : ℝ → ℝ) (b c : ℝ) {p : ℝ} (hp : b < p) :
    extendRight f b c p = f p := by
  simp [extendRight, hp]

theorem extendRight_eq_of_le (f : ℝ → ℝ) (b c : ℝ) {p : ℝ} (hp : p ≤ b) :
    extendRight f b c p = c := by
  simp [extendRight, not_lt.mpr hp]

theorem extendRight_eventuallyEq_right (f : ℝ → ℝ) (b c : ℝ) {p : ℝ}
    (hp : b < p) : extendRight f b c =ᶠ[𝓝 p] f := by
  filter_upwards [Ioi_mem_nhds hp] with q hq
  exact extendRight_eq_of_gt f b c hq

theorem extendRight_eventuallyEq_left (f : ℝ → ℝ) (b c : ℝ) {p : ℝ}
    (hp : p < b) : extendRight f b c =ᶠ[𝓝 p] (fun _ => c) := by
  filter_upwards [Iio_mem_nhds hp] with q hq
  exact extendRight_eq_of_le f b c hq.le

theorem deriv_extendRight_of_gt (f : ℝ → ℝ) (b c : ℝ) {p : ℝ} (hp : b < p) :
    deriv (extendRight f b c) p = deriv f p :=
  (extendRight_eventuallyEq_right f b c hp).deriv_eq

theorem hasDerivAt_extendRight_of_lt (f : ℝ → ℝ) (b c : ℝ) {p : ℝ}
    (hp : p < b) : HasDerivAt (extendRight f b c) 0 p :=
  (hasDerivAt_const p c).congr_of_eventuallyEq
    (extendRight_eventuallyEq_left f b c hp)

theorem deriv_extendRight_of_lt (f : ℝ → ℝ) (b c : ℝ) {p : ℝ} (hp : p < b) :
    deriv (extendRight f b c) p = 0 :=
  (hasDerivAt_extendRight_of_lt f b c hp).deriv

/-- Translation from the right endpoint filter to a positive small parameter. -/
theorem tendsto_sub_endpoint_right (b : ℝ) :
    Tendsto (fun p : ℝ => p - b) (𝓝[>] b) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun p : ℝ => p) (𝓝[>] b) (𝓝 b) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.sub_const b
  · filter_upwards [self_mem_nhdsWithin] with p hp
    change b < p at hp
    change 0 < p - b
    exact sub_pos.mpr hp

/-- A vanishing right slope glues to the zero derivative of the constant side. -/
theorem hasDerivAt_extendRight_endpoint (f : ℝ → ℝ) (b c : ℝ)
    (hvalue : Tendsto (fun ε : ℝ => (f (b + ε) - c) / ε)
      (𝓝[>] 0) (𝓝 0)) : HasDerivAt (extendRight f b c) 0 b := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [slope_def_field, extendRight_eq_of_le f b c hp.le]
  · have h := hvalue.comp (tendsto_sub_endpoint_right b)
    have hquot : Tendsto (fun p : ℝ => (f p - c) / (p - b))
        (𝓝[>] b) (𝓝 0) := by
      simpa only [Function.comp_def, add_sub_cancel] using h
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [slope_def_field, extendRight_eq_of_gt f b c hp]

/-- A finite limit of a scaled derivative implies its unscaled right limit is zero. -/
theorem derivative_right_tendsto_zero_of_scaled (f : ℝ → ℝ) (b k : ℝ)
    (hscaled : Tendsto (fun ε : ℝ => deriv f (b + ε) / ε)
      (𝓝[>] 0) (𝓝 k)) :
    Tendsto (fun p : ℝ => deriv f p) (𝓝[>] b) (𝓝 0) := by
  have heps : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod := hscaled.mul heps
  have hzero : Tendsto (fun ε : ℝ => deriv f (b + ε)) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun ε : ℝ => (deriv f (b + ε) / ε) * ε)
        (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using hprod
    refine hz.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_mul_cancel₀ _ (ne_of_gt hε)
  have h := hzero.comp (tendsto_sub_endpoint_right b)
  simpa only [Function.comp_def, add_sub_cancel] using h

/-- Continuity of the first derivative at the glued endpoint. -/
theorem continuousAt_deriv_extendRight_endpoint (f : ℝ → ℝ) (b c k : ℝ)
    (hvalue : Tendsto (fun ε : ℝ => (f (b + ε) - c) / ε)
      (𝓝[>] 0) (𝓝 0))
    (hscaled : Tendsto (fun ε : ℝ => deriv f (b + ε) / ε)
      (𝓝[>] 0) (𝓝 k)) :
    ContinuousAt (deriv (extendRight f b c)) b := by
  have hb := (hasDerivAt_extendRight_endpoint f b c hvalue).deriv
  apply continuousAt_iff_continuous_left'_right'.mpr
  constructor
  · change Tendsto (deriv (extendRight f b c)) (𝓝[<] b)
      (𝓝 (deriv (extendRight f b c) b))
    rw [hb]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (deriv_extendRight_of_lt f b c hp).symm
  · change Tendsto (deriv (extendRight f b c)) (𝓝[>] b)
      (𝓝 (deriv (extendRight f b c) b))
    rw [hb]
    refine (derivative_right_tendsto_zero_of_scaled f b k hscaled).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (deriv_extendRight_of_gt f b c hp).symm

/-- Global C1 gluing, retaining only C1 assumptions on the open right branch. -/
theorem contDiff_extendRight_of_limits (f : ℝ → ℝ) (b c k : ℝ)
    (hreg : ∀ p : ℝ, b < p → ContDiffAt ℝ 1 f p)
    (hvalue : Tendsto (fun ε : ℝ => (f (b + ε) - c) / ε)
      (𝓝[>] 0) (𝓝 0))
    (hscaled : Tendsto (fun ε : ℝ => deriv f (b + ε) / ε)
      (𝓝[>] 0) (𝓝 k)) : ContDiff ℝ 1 (extendRight f b c) := by
  have hleft {p : ℝ} (hp : p < b) : ContDiffAt ℝ 1 (extendRight f b c) p :=
    contDiffAt_const.congr_of_eventuallyEq (extendRight_eventuallyEq_left f b c hp)
  have hright {p : ℝ} (hp : b < p) : ContDiffAt ℝ 1 (extendRight f b c) p :=
    (hreg p hp).congr_of_eventuallyEq (extendRight_eventuallyEq_right f b c hp)
  apply contDiff_one_iff_deriv.mpr
  constructor
  · intro p
    rcases lt_trichotomy p b with hp | hp | hp
    · exact (hleft hp).differentiableAt_one
    · subst p
      exact (hasDerivAt_extendRight_endpoint f b c hvalue).differentiableAt
    · exact (hright hp).differentiableAt_one
  · apply continuous_iff_continuousAt.mpr
    intro p
    rcases lt_trichotomy p b with hp | hp | hp
    · exact ((hleft hp).derivWithin (m := 0) (by norm_num)).continuousAt
    · subst p
      exact continuousAt_deriv_extendRight_endpoint f b c k hvalue hscaled
    · exact ((hright hp).derivWithin (m := 0) (by norm_num)).continuousAt

/-- A nonzero right second slope cannot match the constant left branch. -/
theorem not_differentiableAt_deriv_extendRight_of_limits (f : ℝ → ℝ) (b c k : ℝ)
    (hk : k ≠ 0)
    (hvalue : Tendsto (fun ε : ℝ => (f (b + ε) - c) / ε)
      (𝓝[>] 0) (𝓝 0))
    (hscaled : Tendsto (fun ε : ℝ => deriv f (b + ε) / ε)
      (𝓝[>] 0) (𝓝 k)) :
    ¬ DifferentiableAt ℝ (deriv (extendRight f b c)) b := by
  intro hd
  have hb := (hasDerivAt_extendRight_endpoint f b c hvalue).deriv
  have hl := hd.hasDerivAt.tendsto_slope_zero_left
  have hr := hd.hasDerivAt.tendsto_slope_zero_right
  have hlzero : Tendsto
      (fun ε : ℝ => ε⁻¹ • (deriv (extendRight f b c) (b + ε) -
        deriv (extendRight f b c) b)) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change ε < 0 at hε
    have hp : b + ε < b := by linarith
    simp [deriv_extendRight_of_lt f b c hp, hb]
  have hrk : Tendsto
      (fun ε : ℝ => ε⁻¹ • (deriv (extendRight f b c) (b + ε) -
        deriv (extendRight f b c) b)) (𝓝[>] 0) (𝓝 k) := by
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hp : b < b + ε := by linarith
    simp [deriv_extendRight_of_gt f b c hp, hb, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hzero : deriv (deriv (extendRight f b c)) b = 0 :=
    tendsto_nhds_unique hl hlzero
  have hk' : deriv (deriv (extendRight f b c)) b = k :=
    tendsto_nhds_unique hr hrk
  exact hk (hk'.symm.trans hzero)

/-- Failure of C2 follows from the stronger failure of differentiability of the derivative. -/
theorem not_contDiffAt_two_extendRight_of_limits (f : ℝ → ℝ) (b c k : ℝ)
    (hk : k ≠ 0)
    (hvalue : Tendsto (fun ε : ℝ => (f (b + ε) - c) / ε)
      (𝓝[>] 0) (𝓝 0))
    (hscaled : Tendsto (fun ε : ℝ => deriv f (b + ε) / ε)
      (𝓝[>] 0) (𝓝 k)) :
    ¬ ContDiffAt ℝ 2 (extendRight f b c) b := by
  intro h
  exact not_differentiableAt_deriv_extendRight_of_limits f b c k hk hvalue hscaled
    (h.derivWithin (m := 1) (by norm_num)).differentiableAt_one

/-- The source extension; the old real-parameter branch remains unchanged. -/
noncomputable def extendedConstant : ℝ → ℝ :=
  extendRight ContinuousBranch.constant 2 1

@[simp] theorem extendedConstant_two : extendedConstant 2 = 1 :=
  extendRight_at_endpoint _ _ _

theorem extendedConstant_eq_of_gt {p : ℝ} (hp : 2 < p) :
    extendedConstant p = ContinuousBranch.constant p :=
  extendRight_eq_of_gt _ _ _ hp

theorem extendedConstant_eq_of_le {p : ℝ} (hp : p ≤ 2) :
    extendedConstant p = 1 :=
  extendRight_eq_of_le _ _ _ hp

/-- Full source gluing from the two asymptotic consequences proved in A14. -/
theorem source_extension_of_limits
    (hvalue : Tendsto (fun ε : ℝ => (ContinuousBranch.constant (2 + ε) - 1) / ε)
      (𝓝[>] 0) (𝓝 0))
    (hscaled : Tendsto (fun ε : ℝ => deriv ContinuousBranch.constant (2 + ε) / ε)
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 4))) :
    ContDiff ℝ 1 extendedConstant ∧
    ContDiffOn ℝ 1 extendedConstant (Ioi 1) ∧
    ¬ DifferentiableAt ℝ (deriv extendedConstant) 2 ∧
    ¬ ContDiffAt ℝ 2 extendedConstant 2 := by
  have hreg : ∀ p : ℝ, 2 < p → ContDiffAt ℝ 1 ContinuousBranch.constant p := by
    intro p hp
    exact (ContinuousBranch.contDiffAt_constant hp).of_le (by simp)
  have hk : Real.pi ^ 2 / 4 ≠ 0 := by positivity
  have hC := contDiff_extendRight_of_limits ContinuousBranch.constant 2 1
    (Real.pi ^ 2 / 4) hreg hvalue hscaled
  exact ⟨hC, hC.contDiffOn,
    not_differentiableAt_deriv_extendRight_of_limits ContinuousBranch.constant 2 1
      (Real.pi ^ 2 / 4) hk hvalue hscaled,
    not_contDiffAt_two_extendRight_of_limits ContinuousBranch.constant 2 1
      (Real.pi ^ 2 / 4) hk hvalue hscaled⟩

end CF.P01.LowerEndpoint

#print axioms CF.P01.LowerEndpoint.contDiff_extendRight_of_limits
#print axioms CF.P01.LowerEndpoint.not_differentiableAt_deriv_extendRight_of_limits
#print axioms CF.P01.LowerEndpoint.source_extension_of_limits
