import CF.P01.ScalarReductionSharp
import Mathlib.Topology.Order.Compact

/-!
# FORM P01 R89 — an attained universal scalar maximum

The source optimization is realized by a continuous equal-angle function
on a compact real interval. Combining finite AM-GM, Jensen and the fair
sign model gives both an all-prescribed-profiles bound and its attainment.
No numerical optimizer, finite enumeration, or certificate is used.

Original P01 source SHA-256:
abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

open MeasureTheory

/-- The exact equal-angle scalar objective in integer dimension d. -/
noncomputable def scalarAngleValue (d : ℕ) (α : ℝ) : ℝ :=
  Real.cos α ^ d - Real.cos ((d : ℝ) * α)

/-- Continuity of the scalar objective on all real angles. -/
theorem scalarAngleValue_continuous (d : ℕ) :
    Continuous (scalarAngleValue d) := by
  change Continuous (fun α : ℝ =>
    Real.cos α ^ d - Real.cos ((d : ℝ) * α))
  exact (Real.continuous_cos.pow d).sub
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- The universal scalar function actually attains its maximum
    on the closed interval of the source theorem. -/
theorem scalarAngleValue_max_exists {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ,
      (0 ≤ α ∧ α ≤ Real.pi / (d : ℝ)) ∧
      (∀ β : ℝ,
        (0 ≤ β ∧ β ≤ Real.pi / (d : ℝ)) →
          scalarAngleValue d β ≤ scalarAngleValue d α) := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hnonempty :
      (Set.Icc (0 : ℝ) (Real.pi / (d : ℝ))).Nonempty := by
    refine ⟨0, ?_⟩
    exact ⟨le_rfl, div_nonneg Real.pi_pos.le hdpos.le⟩
  have hcompact :
      IsCompact (Set.Icc (0 : ℝ) (Real.pi / (d : ℝ))) :=
    isCompact_Icc
  obtain ⟨α, hα, hmax⟩ :=
    hcompact.exists_isMaxOn hnonempty
      (scalarAngleValue_continuous d).continuousOn
  refine ⟨α, (Set.mem_Icc.mp hα), ?_⟩
  intro β hβ
  exact hmax (Set.mem_Icc.mpr hβ)

/-- A dimension-dependent single maximum bounds every prescribed mean
    profile and is attained by an actual fair-sign probability model. -/
theorem universal_scalar_maximum_and_witness
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ r : Fin d → ℝ,
        (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
          prescribedMeanProfile r ≤ scalarAngleValue d α) ∧
      (∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
        ‖factorizationDefect fairCoin W‖ = scalarAngleValue d α) := by
  obtain ⟨α, hα, hmax⟩ := scalarAngleValue_max_exists hd
  refine ⟨α, hα.1, hα.2, ?_, ?_⟩
  · intro r hr
    obtain ⟨β, hβ0, hβπ, hBound⟩ :=
      prescribed_profile_dominated_by_scalar hd r hr
    change prescribedMeanProfile r ≤ scalarAngleValue d β at hBound
    exact hBound.trans (hmax β ⟨hβ0, hβπ⟩)
  · obtain ⟨W, hUnit, hMean, hDefect⟩ :=
      scalar_equal_angle_attained hd α hα.1 hα.2
    exact ⟨W, hUnit, hMean, hDefect⟩

/-- The same maximum bounds arbitrary dependent complex couplings. -/
theorem arbitrary_coupling_le_scalar_max
    {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ)
    (hMax : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
        prescribedMeanProfile r ≤ scalarAngleValue d α)
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i) :
    ‖factorizationDefect μ Z‖ ≤ scalarAngleValue d α := by
  exact (profile_global_prescribed_upper μ Z r hMeas hUnit hMean).trans
    (hMax r hr)

end CF.P01

#print axioms CF.P01.scalarAngleValue_continuous
#print axioms CF.P01.scalarAngleValue_max_exists
#print axioms CF.P01.universal_scalar_maximum_and_witness
#print axioms CF.P01.arbitrary_coupling_le_scalar_max
