import CF.P01.GammaDistanceDefs
import CF.P01.ContinuousBranch
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# P01 A15: exact angular identities for Gamma distance

The full closed half-arc is retained. The stationary identity is obtained
from an exact sum-of-squares identity, before any maximization argument.
-/

open Set Filter
open scoped Topology

namespace CF.P01.GammaDistance

theorem cos_nonneg_half_arc {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

theorem cos_pos_half_arc {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

theorem continuous_angularSquare {α : ℝ} (hα : 0 ≤ α) :
    Continuous (angularSquare α) := by
  exact (continuous_const.add
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * α)).comp Real.continuous_cos)).sub
    ((continuous_const.mul
      ((Real.continuous_rpow_const hα).comp Real.continuous_cos)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

theorem continuousOn_angularSquare {α : ℝ} (hα : 0 < α) :
    ContinuousOn (angularSquare α) (Icc 0 (Real.pi / 2)) :=
  (continuous_angularSquare hα.le).continuousOn

@[simp] theorem angularSquare_zero (α : ℝ) : angularSquare α 0 = 0 := by
  norm_num [angularSquare]

theorem angularSquare_half_pi {α : ℝ} (hα : 0 < α) :
    angularSquare α (Real.pi / 2) = 1 := by
  have h2α : 2 * α ≠ 0 := by positivity
  simp [angularSquare, Real.zero_rpow hα.ne', Real.zero_rpow h2α]

/-- The exact first angular derivative on the open positive-cosine arc. -/
theorem hasDerivAt_angularSquare (α θ : ℝ) (hc : 0 < Real.cos θ) :
    HasDerivAt (angularSquare α)
      (2 * α * Real.cos θ ^ (α - 1) * ContinuousBranch.equation (α + 1) θ) θ := by
  have hpow : Real.cos θ ^ (2 * α - 1) =
      Real.cos θ ^ (α - 1) * Real.cos θ ^ α := by
    rw [← Real.rpow_add hc]
    congr 1
    ring
  have hsin : Real.sin ((α + 1) * θ) =
      Real.sin (α * θ) * Real.cos θ + Real.cos (α * θ) * Real.sin θ := by
    rw [show (α + 1) * θ = α * θ + θ by ring, Real.sin_add]
  have hpow1 : Real.cos θ ^ α = Real.cos θ ^ (α - 1) * Real.cos θ := by
    rw [← Real.rpow_add_one hc.ne']
    congr 1
    ring
  have h := ((hasDerivAt_const θ (1 : ℝ)).add
    ((Real.hasDerivAt_cos θ).rpow_const (p := 2 * α) (Or.inl hc.ne'))).sub
    ((((Real.hasDerivAt_cos θ).rpow_const (p := α) (Or.inl hc.ne')).const_mul 2).mul
      (((hasDerivAt_id θ).const_mul α).cos))
  change HasDerivAt (angularSquare α) _ θ at h
  apply h.congr_deriv
  simp only [ContinuousBranch.equation, ContinuousBranch.denominator,
    add_sub_cancel_right, hsin, hpow, hpow1, id_eq]
  ring

/-- An exact orthogonal decomposition, valid before imposing stationarity. -/
theorem angularSquare_eq_sum_sq (α θ : ℝ) (hc : 0 < Real.cos θ) :
    angularSquare α θ = ContinuousBranch.value (α + 1) θ ^ 2 +
      ContinuousBranch.equation (α + 1) θ ^ 2 := by
  have hpow : Real.cos θ ^ (2 * α) = (Real.cos θ ^ α) ^ 2 := by
    rw [mul_comm 2 α, Real.rpow_mul hc.le, Real.rpow_two]
  simp only [angularSquare, ContinuousBranch.value, ContinuousBranch.equation,
    ContinuousBranch.denominator, add_sub_cancel_right, hpow,
    Real.rpow_add_one hc.ne', show (α + 1) * θ = α * θ + θ by ring,
    Real.cos_add, Real.sin_add]
  calc
    1 + (Real.cos θ ^ α) ^ 2 - 2 * Real.cos θ ^ α * Real.cos (α * θ) =
        (Real.cos θ ^ α - Real.cos (α * θ)) ^ 2 + Real.sin (α * θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (α * θ)]
    _ = ((Real.cos θ ^ α - Real.cos (α * θ)) ^ 2 + Real.sin (α * θ) ^ 2) *
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      rw [Real.sin_sq_add_cos_sq]
      ring
    _ = _ := by ring

theorem angularSquare_eq_value_sq_of_stationary {α θ : ℝ}
    (hc : 0 < Real.cos θ) (he : ContinuousBranch.equation (α + 1) θ = 0) :
    angularSquare α θ = ContinuousBranch.value (α + 1) θ ^ 2 := by
  rw [angularSquare_eq_sum_sq α θ hc, he]
  simp

theorem angularSquare_angle {α : ℝ} (hα : 1 < α) :
    angularSquare α (ContinuousBranch.angle (α + 1)) =
      ContinuousBranch.constant (α + 1) ^ 2 := by
  have hp : 2 < α + 1 := by linarith
  exact angularSquare_eq_value_sq_of_stationary
    (ContinuousBranch.cos_pos_on_domain hp
      ⟨(ContinuousBranch.angle_pos hp).le, (ContinuousBranch.angle_spec hp).1.2.le⟩)
    (ContinuousBranch.angle_spec hp).2

/-- The common estimate excludes all later angular lobes at once. -/
theorem value_later_lobe_bounds {p θ : ℝ} (hp : 2 < p)
    (hθ : θ ∈ Icc (Real.pi / p) (Real.pi / 2)) :
    -1 ≤ ContinuousBranch.value p θ ∧
      ContinuousBranch.value p θ ≤ 1 + Real.cos (Real.pi / p) ^ p := by
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ θ := le_trans (div_pos Real.pi_pos hp0).le hθ.1
  have hc := cos_nonneg_half_arc ⟨hθ0, hθ.2⟩
  have hcos : Real.cos θ ≤ Real.cos (Real.pi / p) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos hp0).le
      (by linarith [hθ.2, Real.pi_pos]) hθ.1
  have hpow := Real.rpow_le_rpow hc hcos hp0.le
  have hnonneg := Real.rpow_nonneg hc p
  dsimp [ContinuousBranch.value]
  constructor
  · linarith [Real.cos_le_one (p * θ)]
  · linarith [Real.neg_one_le_cos (p * θ)]

theorem value_sq_lt_constant_sq_on_later_lobes {p θ : ℝ} (hp : 2 < p)
    (hθ : θ ∈ Icc (Real.pi / p) (Real.pi / 2)) :
    ContinuousBranch.value p θ ^ 2 < ContinuousBranch.constant p ^ 2 := by
  have hb := value_later_lobe_bounds hp hθ
  have hu := lt_of_le_of_lt hb.2 (ContinuousBranch.constant_gt_endpoint hp)
  have hl : 0 < ContinuousBranch.constant p + ContinuousBranch.value p θ := by
    linarith [ContinuousBranch.constant_gt_one hp]
  have h := mul_pos (sub_pos.mpr hu) hl
  nlinarith

end CF.P01.GammaDistance
