import CF.P01.GammaAngular

/-!
# P01 A15: complete scalar optimization on the full Gamma half-arc

Compactness produces a maximum. Its value exceeds both endpoint values,
so the exact derivative forces stationarity. The accepted first-lobe root
is unique, and the common later-lobe estimate excludes every other lobe.
-/

open Set Filter
open scoped Topology

namespace CF.P01.GammaDistance

theorem eq_angle_of_isMaxOn_angularSquare {α θ : ℝ} (hα : 1 < α)
    (hθ : θ ∈ Icc 0 (Real.pi / 2))
    (hmax : IsMaxOn (angularSquare α) (Icc 0 (Real.pi / 2)) θ) :
    θ = ContinuousBranch.angle (α + 1) := by
  have hα0 : 0 < α := by linarith
  have hp : 2 < α + 1 := by linarith
  have ha : ContinuousBranch.angle (α + 1) ∈ Icc 0 (Real.pi / 2) :=
    ⟨(ContinuousBranch.angle_pos hp).le, (ContinuousBranch.angle_lt_half_pi hp).le⟩
  have hcmp : ContinuousBranch.constant (α + 1) ^ 2 ≤ angularSquare α θ := by
    simpa only [Set.mem_setOf_eq, angularSquare_angle hα] using hmax ha
  have htop : 1 < angularSquare α θ := by
    have hc := ContinuousBranch.constant_gt_one hp
    nlinarith
  have hzero : θ ≠ 0 := by
    intro he
    rw [he, angularSquare_zero] at htop
    linarith
  have hend : θ ≠ Real.pi / 2 := by
    intro he
    rw [he, angularSquare_half_pi hα0] at htop
    exact lt_irrefl 1 htop
  have hlo : 0 < θ := lt_of_le_of_ne hθ.1 hzero.symm
  have hhi : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hend
  have hc := cos_pos_half_arc ⟨hθ.1, hhi⟩
  have hz := (hmax.isLocalMax (Icc_mem_nhds hlo hhi)).hasDerivAt_eq_zero
    (hasDerivAt_angularSquare α θ hc)
  have hfac : 0 < 2 * α * Real.cos θ ^ (α - 1) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hc _)
  have he : ContinuousBranch.equation (α + 1) θ = 0 :=
    (mul_eq_zero.mp hz).resolve_left hfac.ne'
  by_cases hfirst : θ < Real.pi / (α + 1)
  · exact ContinuousBranch.eq_angle_of_stationary hp ⟨hlo, hfirst⟩ he
  · have hlate := value_sq_lt_constant_sq_on_later_lobes hp
      ⟨not_lt.mp hfirst, hθ.2⟩
    rw [angularSquare_eq_value_sq_of_stationary hc he] at hcmp
    exact False.elim ((not_le_of_gt hlate) hcmp)

/-- The source bound on the entire closed half-arc, including both endpoints. -/
theorem angularSquare_le_constant_sq {α θ : ℝ} (hα : 1 < α)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    angularSquare α θ ≤ ContinuousBranch.constant (α + 1) ^ 2 := by
  have hne : (Icc (0 : ℝ) (Real.pi / 2)).Nonempty :=
    ⟨0, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuousOn_angularSquare (show 0 < α by linarith))
  have he := eq_angle_of_isMaxOn_angularSquare hα hm hmax
  simpa only [Set.mem_setOf_eq, he, angularSquare_angle hα] using hmax hθ

/-- All equality cases on the full half-arc; later lobes are explicitly excluded. -/
theorem angularSquare_eq_constant_sq_iff {α θ : ℝ} (hα : 1 < α)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    angularSquare α θ = ContinuousBranch.constant (α + 1) ^ 2 ↔
      θ = ContinuousBranch.angle (α + 1) := by
  constructor
  · intro he
    apply eq_angle_of_isMaxOn_angularSquare hα hθ
    intro u hu
    rw [he]
    exact angularSquare_le_constant_sq hα hu
  · intro he
    rw [he, angularSquare_angle hα]

theorem angularSquare_lt_constant_sq_of_ne {α θ : ℝ} (hα : 1 < α)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (hne : θ ≠ ContinuousBranch.angle (α + 1)) :
    angularSquare α θ < ContinuousBranch.constant (α + 1) ^ 2 := by
  exact lt_of_le_of_ne (angularSquare_le_constant_sq hα hθ)
    (fun he => hne ((angularSquare_eq_constant_sq_iff hα hθ).mp he))

end CF.P01.GammaDistance
