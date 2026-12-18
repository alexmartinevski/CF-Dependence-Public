import CF.P01.SaturationBoundary

/-!
# FORM P01 R57 — exact analytic one-coordinate saturation splitting

This module gives an explicit (not searched) geometric endpoint in the
saturated P01 domain. Let B be the sum of all OTHER arccos angles.
For 0 < r < 1 with B + arccos r >= pi, necessarily B > pi/2.
The new upper endpoint is

  cap(B) = 1                     if B >= pi
         = cos(pi-B)             if B < pi.

It lies in (0,1], contains r below it, and makes the upper
endpoint either a cube face or the angle-sum boundary.
The lower endpoint is coordinate 0. The splitting weight
lambda = r/cap(B) is therefore intrinsic.
-/

namespace CF.P01

/-- Natural upper endpoint for the one-coordinate saturated slice. -/
noncomputable def saturationCap (B : ℝ) : ℝ :=
  if Real.pi ≤ B then 1 else Real.cos (Real.pi - B)

/-- A fractional coordinate in the saturated set forces the
    sum of all other angles to exceed pi/2. -/
theorem saturated_remaining_angle_gt_half_pi
    (B r : ℝ) (hr : 0 < r)
    (hSat : Real.pi ≤ B + Real.arccos r) :
    Real.pi / 2 < B := by
  have hθ : Real.arccos r < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr hr
  linarith

/-- The saturated cap is always strictly positive and at most 1
    once the other coordinates have total angle above pi/2. -/
theorem saturationCap_pos_le_one
    (B : ℝ) (hB : Real.pi / 2 < B) :
    0 < saturationCap B ∧ saturationCap B ≤ 1 := by
  by_cases htop : Real.pi ≤ B
  · simp [saturationCap, htop]
  · have hBπ : B < Real.pi := lt_of_not_ge htop
    have hangle : Real.pi - B ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    have hc : 0 < Real.cos (Real.pi - B) :=
      Real.cos_pos_of_mem_Ioo hangle
    simp only [saturationCap, if_neg htop]
    exact ⟨hc, Real.cos_le_one _⟩

/-- Every saturated original coordinate is below the explicit cap. -/
theorem saturationCap_ge_coordinate
    (B r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hSat : Real.pi ≤ B + Real.arccos r) :
    r ≤ saturationCap B := by
  by_cases htop : Real.pi ≤ B
  · simpa [saturationCap, htop] using hr1
  · have hBπ : B < Real.pi := lt_of_not_ge htop
    have hangle0 : 0 ≤ Real.pi - B := by linarith
    have hangle_le : Real.pi - B ≤ Real.arccos r := by linarith
    have hθπ : Real.arccos r ≤ Real.pi :=
      Real.arccos_le_pi _
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      hangle0 hθπ hangle_le
    have hcosr : Real.cos (Real.arccos r) = r :=
      Real.cos_arccos (by linarith) hr1
    rw [hcosr] at hcos
    simpa only [saturationCap, if_neg htop] using hcos

/-- The upper endpoint is either at coordinate 1, or lies exactly
    on the angle-sum-pi saturation boundary. -/
theorem saturationCap_endpoint
    (B : ℝ) (hB : Real.pi / 2 < B) :
    (Real.pi ≤ B ∧ saturationCap B = 1) ∨
      (B < Real.pi ∧
        B + Real.arccos (saturationCap B) = Real.pi) := by
  by_cases htop : Real.pi ≤ B
  · exact Or.inl ⟨htop, by simp [saturationCap, htop]⟩
  · right
    have hlt : B < Real.pi := lt_of_not_ge htop
    have hzero : 0 ≤ Real.pi - B := by linarith
    have hpi : Real.pi - B ≤ Real.pi := by
      linarith [Real.pi_pos]
    have hc : saturationCap B = Real.cos (Real.pi - B) := by
      simp [saturationCap, htop]
    rw [hc, Real.arccos_cos hzero hpi]
    exact ⟨hlt, by ring⟩

/-- Every slice with other-angle sum >= pi/2 remains saturated
    at coordinate zero. -/
theorem saturation_zero_endpoint
    (B : ℝ) (hB : Real.pi / 2 ≤ B) :
    Real.pi ≤ B + Real.arccos (0 : ℝ) := by
  rw [Real.arccos_zero]
  linarith

/-- Exact one-coordinate convex splitting of a fractional saturated
    point, with a natural coefficient r/cap(B). Continuing on the
    upper endpoint either reaches the angle boundary or a cube face. -/
theorem saturation_coordinate_split
    (B r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hSat : Real.pi ≤ B + Real.arccos r) :
    ∃ c weight : ℝ,
      0 < c ∧ c ≤ 1 ∧
      0 ≤ weight ∧ weight ≤ 1 ∧
      r = weight * c + (1 - weight) * 0 ∧
      Real.pi ≤ B + Real.arccos (0 : ℝ) ∧
      ((Real.pi ≤ B ∧ c = 1) ∨
        (B < Real.pi ∧ B + Real.arccos c = Real.pi)) := by
  have hB : Real.pi / 2 < B :=
    saturated_remaining_angle_gt_half_pi B r hr0 hSat
  let c := saturationCap B
  have hc : 0 < c ∧ c ≤ 1 := saturationCap_pos_le_one B hB
  have hrc : r ≤ c :=
    saturationCap_ge_coordinate B r hr0.le hr1.le hSat
  refine ⟨c, r / c, hc.1, hc.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg hr0.le hc.1.le
  · exact (div_le_one hc.1).mpr hrc
  · field_simp [ne_of_gt hc.1]
    ring
  · exact saturation_zero_endpoint B hB.le
  · exact saturationCap_endpoint B hB

end CF.P01

#print axioms CF.P01.saturated_remaining_angle_gt_half_pi
#print axioms CF.P01.saturationCap_pos_le_one
#print axioms CF.P01.saturationCap_ge_coordinate
#print axioms CF.P01.saturationCap_endpoint
#print axioms CF.P01.saturation_zero_endpoint
#print axioms CF.P01.saturation_coordinate_split
