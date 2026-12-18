import CF.P01.GammaKernel
import CF.P01.ContinuousBranch
import CF.P01.GammaAngularSmall
import CF.P01.GammaAngularLarge

/-!
# P01 A15: exact Gamma frequency coordinates

The absolute-frequency angle covers precisely the nonnegative open half-arc.
Its inverse records both signs, including the degenerate zero-angle case.
The scalar optimization is transferred to the original complex distance
using nonnegativity, so all maximizing frequencies are classified exactly.
-/

open Set

namespace CF.P01.GammaDistance

theorem tan_angleCoord (t : ℝ) : Real.tan (angleCoord t) = |t| :=
  Real.tan_arctan _

theorem angleCoord_tan {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    angleCoord (Real.tan θ) = θ := by
  rw [angleCoord, abs_of_nonneg
    (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1 hθ.2.le)]
  exact Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2

theorem angleCoord_eq_iff_abs_eq_tan {θ : ℝ}
    (hθ : θ ∈ Ico 0 (Real.pi / 2)) (t : ℝ) :
    angleCoord t = θ ↔ |t| = Real.tan θ := by
  constructor
  · intro h
    simpa only [tan_angleCoord] using congrArg Real.tan h
  · intro h
    dsimp [angleCoord]
    rw [h]
    exact Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) hθ.2

/-- Exact inversion on the full angular range, with both signs retained. -/
theorem angleCoord_eq_iff {θ : ℝ}
    (hθ : θ ∈ Ico 0 (Real.pi / 2)) (t : ℝ) :
    angleCoord t = θ ↔ t = Real.tan θ ∨ t = -Real.tan θ := by
  rw [angleCoord_eq_iff_abs_eq_tan hθ]
  exact abs_eq (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1 hθ.2.le)

theorem range_angleCoord : Set.range angleCoord = Ico 0 (Real.pi / 2) := by
  ext θ
  constructor
  · rintro ⟨t, rfl⟩
    exact angleCoord_mem_Ico t
  · intro hθ
    exact ⟨Real.tan θ, angleCoord_tan hθ⟩

@[simp] theorem angleCoord_eq_zero_iff (t : ℝ) : angleCoord t = 0 ↔ t = 0 := by
  simp [angleCoord]

theorem angleCoord_pos_iff (t : ℝ) : 0 < angleCoord t ↔ t ≠ 0 := by
  simp [angleCoord, Real.arctan_pos]

theorem tan_angle_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.tan (ContinuousBranch.angle p) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (ContinuousBranch.angle_pos hp)
    (ContinuousBranch.angle_lt_half_pi hp)

theorem angleCoord_tan_angle {p : ℝ} (hp : 2 < p) :
    angleCoord (Real.tan (ContinuousBranch.angle p)) = ContinuousBranch.angle p :=
  angleCoord_tan ⟨(ContinuousBranch.angle_pos hp).le,
    ContinuousBranch.angle_lt_half_pi hp⟩

theorem angleCoord_eq_angle_iff {p : ℝ} (hp : 2 < p) (t : ℝ) :
    angleCoord t = ContinuousBranch.angle p ↔
      t = Real.tan (ContinuousBranch.angle p) ∨
        t = -Real.tan (ContinuousBranch.angle p) :=
  angleCoord_eq_iff ⟨(ContinuousBranch.angle_pos hp).le,
    ContinuousBranch.angle_lt_half_pi hp⟩ t

/-- At every finite frequency the small-shape supremum is strictly unattained. -/
theorem distance_lt_one_of_small {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    distance α t < 1 := by
  apply (sq_lt_sq₀ (distance_nonneg α t) zero_le_one).mp
  rw [distance_sq_eq_angularSquare, one_pow]
  exact angularSquare_lt_one_of_small hα hα1 (angleCoord_mem_Ico t)

/-- The original complex distance is bounded at every real frequency. -/
theorem distance_le_constant {α : ℝ} (hα : 1 < α) (t : ℝ) :
    distance α t ≤ ContinuousBranch.constant (α + 1) := by
  have hp : 2 < α + 1 := by linarith
  have hc : 0 ≤ ContinuousBranch.constant (α + 1) := by
    linarith [ContinuousBranch.constant_gt_one hp]
  apply (sq_le_sq₀ (distance_nonneg α t) hc).mp
  rw [distance_sq_eq_angularSquare]
  exact angularSquare_le_constant_sq hα
    ⟨angleCoord_nonneg t, (angleCoord_lt_half_pi t).le⟩

theorem distance_eq_constant_iff_angleCoord_eq {α : ℝ} (hα : 1 < α) (t : ℝ) :
    distance α t = ContinuousBranch.constant (α + 1) ↔
      angleCoord t = ContinuousBranch.angle (α + 1) := by
  have hp : 2 < α + 1 := by linarith
  have hc : 0 ≤ ContinuousBranch.constant (α + 1) := by
    linarith [ContinuousBranch.constant_gt_one hp]
  calc
    distance α t = ContinuousBranch.constant (α + 1) ↔
        distance α t ^ 2 = ContinuousBranch.constant (α + 1) ^ 2 :=
      (sq_eq_sq₀ (distance_nonneg α t) hc).symm
    _ ↔ angleCoord t = ContinuousBranch.angle (α + 1) := by
      rw [distance_sq_eq_angularSquare]
      exact angularSquare_eq_constant_sq_iff hα
        ⟨angleCoord_nonneg t, (angleCoord_lt_half_pi t).le⟩

/-- All maximizing frequencies, with no restriction to the positive half-axis. -/
theorem distance_eq_constant_iff {α : ℝ} (hα : 1 < α) (t : ℝ) :
    distance α t = ContinuousBranch.constant (α + 1) ↔
      t = Real.tan (ContinuousBranch.angle (α + 1)) ∨
        t = -Real.tan (ContinuousBranch.angle (α + 1)) :=
  (distance_eq_constant_iff_angleCoord_eq hα t).trans
    (angleCoord_eq_angle_iff (by linarith) t)

theorem distance_tan_angle_eq_constant {α : ℝ} (hα : 1 < α) :
    distance α (Real.tan (ContinuousBranch.angle (α + 1))) =
      ContinuousBranch.constant (α + 1) :=
  (distance_eq_constant_iff hα _).mpr (Or.inl rfl)

theorem distance_neg_tan_angle_eq_constant {α : ℝ} (hα : 1 < α) :
    distance α (-Real.tan (ContinuousBranch.angle (α + 1))) =
      ContinuousBranch.constant (α + 1) :=
  (distance_eq_constant_iff hα _).mpr (Or.inr rfl)

theorem distance_lt_constant_of_ne {α : ℝ} (hα : 1 < α) (t : ℝ)
    (hpos : t ≠ Real.tan (ContinuousBranch.angle (α + 1)))
    (hneg : t ≠ -Real.tan (ContinuousBranch.angle (α + 1))) :
    distance α t < ContinuousBranch.constant (α + 1) := by
  apply lt_of_le_of_ne (distance_le_constant hα t)
  intro he
  exact ((distance_eq_constant_iff hα t).mp he).elim hpos hneg

end CF.P01.GammaDistance
