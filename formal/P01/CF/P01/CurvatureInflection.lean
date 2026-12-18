import CF.P01.CurvatureEndpoint

/-!
# P01 A10: the unique inflection point

The exact endpoint limit, strict decrease on `(2,3)`, and the natural
`p >= 3` exclusion are combined by the intermediate value theorem.  The
inflection point is not numerically localized beyond its exact interval.
-/

namespace CF.P01.Curvature

open Set Filter
open scoped Topology
open CF.P01.ContinuousBranch

/-- `Psi` is strictly decreasing on the complete transition interval. -/
theorem strictAntiOn_curvaturePsi_two_three :
    StrictAntiOn curvaturePsi (Set.Ioo (2 : ℝ) 3) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo (2 : ℝ) 3)
  · intro p hp
    have hpi : p ∈ Set.Ioo (2 : ℝ) 3 := by
      simpa only [interior_Ioo] using hp
    exact (hasDerivAt_curvaturePsi hpi.1).continuousAt.continuousWithinAt
  · intro p hp
    have hpi : p ∈ Set.Ioo (2 : ℝ) 3 := by
      simpa only [interior_Ioo] using hp
    exact curvaturePsi_deriv_neg hpi.1 hpi.2

/-- A point immediately to the right of two has `Psi>1`. -/
theorem exists_curvaturePsi_gt_one :
    ∃ p ∈ Set.Ioo (2 : ℝ) 3, 1 < curvaturePsi p := by
  have hgt : ∀ᶠ p : ℝ in 𝓝[>] 2, 1 < curvaturePsi p :=
    curvaturePsi_tendsto_two_right.eventually
      (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hnear0 : ∀ᶠ p : ℝ in 𝓝 2, p < 3 :=
    Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)
  have hnear : ∀ᶠ p : ℝ in 𝓝[>] 2, p < 3 :=
    hnear0.filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ p : ℝ in 𝓝[>] 2,
      p ∈ Set.Ioo (2 : ℝ) 3 ∧ 1 < curvaturePsi p := by
    filter_upwards [self_mem_nhdsWithin, hnear, hgt] with p hp hp3 hpsi
    exact ⟨⟨hp, hp3⟩, hpsi⟩
  exact hall.exists

/-- There is exactly one parameter in `(2,3)` where `Psi=1`. -/
theorem exists_unique_inflection_parameter :
    ∃! p : ℝ, p ∈ Set.Ioo (2 : ℝ) 3 ∧ curvaturePsi p = 1 := by
  obtain ⟨a, ha, hpsiA⟩ := exists_curvaturePsi_gt_one
  have hpsi3 : curvaturePsi 3 < 1 :=
    curvaturePsi_lt_one_of_three_le (by norm_num) le_rfl
  have hcont : ContinuousOn curvaturePsi (Set.Icc a 3) := by
    intro p hp
    have hp2 : 2 < p := lt_of_lt_of_le ha.1 hp.1
    exact (hasDerivAt_curvaturePsi hp2).continuousAt.continuousWithinAt
  obtain ⟨p₀, hp₀, heq⟩ := intermediate_value_Icc' ha.2.le hcont
    (show (1 : ℝ) ∈ Set.Icc (curvaturePsi 3) (curvaturePsi a) from
      ⟨hpsi3.le, hpsiA.le⟩)
  have hap : a < p₀ := by
    refine lt_of_le_of_ne hp₀.1 ?_
    intro h
    have heqa : curvaturePsi a = 1 := by
      simpa [h] using heq
    linarith
  have hp3 : p₀ < 3 := by
    refine lt_of_le_of_ne hp₀.2 ?_
    intro h
    have heq3 : curvaturePsi p₀ = curvaturePsi 3 := by
      rw [h]
    linarith
  have hpI : p₀ ∈ Set.Ioo (2 : ℝ) 3 := ⟨lt_trans ha.1 hap, hp3⟩
  refine ⟨p₀, ⟨hpI, heq⟩, ?_⟩
  intro q hq
  apply strictAntiOn_curvaturePsi_two_three.injOn hq.1 hpI
  exact hq.2.trans heq.symm

noncomputable def inflectionPoint : ℝ :=
  (exists_unique_inflection_parameter).exists.choose

theorem inflectionPoint_spec :
    inflectionPoint ∈ Set.Ioo (2 : ℝ) 3 ∧
      curvaturePsi inflectionPoint = 1 :=
  (exists_unique_inflection_parameter).exists.choose_spec

theorem eq_inflectionPoint_of_Psi_eq_one {p : ℝ}
    (hp : p ∈ Set.Ioo (2 : ℝ) 3) (heq : curvaturePsi p = 1) :
    p = inflectionPoint :=
  (exists_unique_inflection_parameter).unique ⟨hp, heq⟩ inflectionPoint_spec

/-- `Psi` lies above one exactly before the unique transition. -/
theorem curvaturePsi_gt_one_before {p : ℝ}
    (hp : 2 < p) (hpi : p < inflectionPoint) :
    1 < curvaturePsi p := by
  have hpI : p ∈ Set.Ioo (2 : ℝ) 3 :=
    ⟨hp, lt_trans hpi inflectionPoint_spec.1.2⟩
  have h := strictAntiOn_curvaturePsi_two_three
    hpI inflectionPoint_spec.1 hpi
  rw [inflectionPoint_spec.2] at h
  exact h

/-- `Psi` lies below one at every parameter after the transition. -/
theorem curvaturePsi_lt_one_after {p : ℝ}
    (hip : inflectionPoint < p) :
    curvaturePsi p < 1 := by
  by_cases hp3 : p < 3
  · have hpI : p ∈ Set.Ioo (2 : ℝ) 3 :=
      ⟨lt_trans inflectionPoint_spec.1.1 hip, hp3⟩
    have h := strictAntiOn_curvaturePsi_two_three
      inflectionPoint_spec.1 hpI hip
    rw [inflectionPoint_spec.2] at h
    exact h
  · have hp3le : 3 ≤ p := le_of_not_gt hp3
    exact curvaturePsi_lt_one_of_three_le
      (lt_trans inflectionPoint_spec.1.1 hip) hp3le

/-- Exact signs of the second derivative around the unique inflection. -/
theorem constant_second_deriv_inflection_signs :
    (∀ p, 2 < p → p < inflectionPoint →
      0 < deriv (deriv constant) p) ∧
    deriv (deriv constant) inflectionPoint = 0 ∧
    (∀ p, inflectionPoint < p →
      deriv (deriv constant) p < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hpi
    exact (constant_second_deriv_sign_iff hp).1.mpr
      (curvaturePsi_gt_one_before hp hpi)
  · exact (constant_second_deriv_sign_iff inflectionPoint_spec.1.1).2.2.mpr
      inflectionPoint_spec.2
  · intro p hip
    have hp : 2 < p := lt_trans inflectionPoint_spec.1.1 hip
    exact (constant_second_deriv_sign_iff hp).2.1.mpr
      (curvaturePsi_lt_one_after hip)

/-- Complete source unique-inflection theorem. -/
theorem source_unique_inflection :
    inflectionPoint ∈ Set.Ioo (2 : ℝ) 3 ∧
    deriv (deriv constant) inflectionPoint = 0 ∧
    (∀ p, 2 < p → p < inflectionPoint →
      0 < deriv (deriv constant) p) ∧
    (∀ p, inflectionPoint < p →
      deriv (deriv constant) p < 0) := by
  exact ⟨inflectionPoint_spec.1,
    constant_second_deriv_inflection_signs.2.1,
    constant_second_deriv_inflection_signs.1,
    constant_second_deriv_inflection_signs.2.2⟩

end CF.P01.Curvature

#print axioms CF.P01.Curvature.exists_unique_inflection_parameter
#print axioms CF.P01.Curvature.source_unique_inflection
