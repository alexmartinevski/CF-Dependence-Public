import CF.P01.EqualAngleAMGM

/-!
# FORM P01 R84 — universal prescribed-profile upper reduction

The already verified general P01 profile is
prod r_i - cos(min(sum arccos(r_i), pi)).
Finite AM-GM + cosine Jensen reduce the unrestricted mean vector
to equal angles without independence, numerical optimization, or
a log-cosine singularity at zero.

This file handles the unsaturated and saturated domains separately.
It does not claim the scalar maximizer has been identified.
-/

namespace CF.P01

/-- Every first-quadrant angle vector has a first-quadrant average. -/
theorem cosine_average_angle_in_first_quadrant
    {d : ℕ} (hd : 0 < d)
    (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    0 ≤ (∑ i : Fin d, θ i) / (d : ℝ) ∧
      (∑ i : Fin d, θ i) / (d : ℝ) ≤ Real.pi / 2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsum0 : 0 ≤ (∑ i : Fin d, θ i) :=
    Finset.sum_nonneg (fun i hi => (hθ i).1)
  have hsumhi : (∑ i : Fin d, θ i) ≤
      (d : ℝ) * (Real.pi / 2) := by
    calc
      (∑ i : Fin d, θ i) ≤
          (∑ _i : Fin d, Real.pi / 2) :=
            Finset.sum_le_sum (fun i hi => (hθ i).2)
      _ = (d : ℝ) * (Real.pi / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  constructor
  · exact div_nonneg hsum0 hdpos.le
  · exact (div_le_iff₀ hdpos).2 (by linarith)

/-- In the saturated domain sum theta >= pi, the product is bounded
    by the boundary equal-angle product cos(pi/d)^d. -/
theorem cosine_saturated_equal_angle_bound
    {d : ℕ} (hd : 2 ≤ d)
    (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2)
    (hS : Real.pi ≤ ∑ i : Fin d, θ i) :
    (∏ i : Fin d, Real.cos (θ i)) ≤
      Real.cos (Real.pi / (d : ℝ)) ^ d := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hAvgRange :=
    cosine_average_angle_in_first_quadrant hdposNat θ hθ
  have hPiAvg : Real.pi / (d : ℝ) ≤
      (∑ i : Fin d, θ i) / (d : ℝ) :=
    div_le_div_of_nonneg_right hS hdpos.le
  have hPiDiv0 : 0 ≤ Real.pi / (d : ℝ) :=
    div_nonneg Real.pi_pos.le hdpos.le
  have hAvgPi :
      (∑ i : Fin d, θ i) / (d : ℝ) ≤ Real.pi := by
    linarith [hAvgRange.2, Real.pi_pos]
  have hCosLe : Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) ≤
      Real.cos (Real.pi / (d : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hPiDiv0 hAvgPi hPiAvg
  have hCosNonneg :
      0 ≤ Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hAvgRange.1], hAvgRange.2⟩
  have hMajor := cosine_equal_angle_majorization hdposNat θ hθ
  exact hMajor.trans (pow_le_pow_left₀ hCosNonneg hCosLe d)

/-- The exact P01 profile, before saturation, is bounded by the
    scalar equal-angle profile at the average angle. -/
theorem prescribed_profile_unsaturated_equal_angle
    {d : ℕ} (hd : 0 < d)
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    prescribedMeanProfile r ≤
      Real.cos ((∑ i : Fin d, Real.arccos (r i)) / (d : ℝ)) ^ d -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  have hθ : ∀ i, 0 ≤ Real.arccos (r i) ∧
      Real.arccos (r i) ≤ Real.pi / 2 := by
    intro i
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (hr i).1⟩
  have hCos (i : Fin d) : Real.cos (Real.arccos (r i)) = r i :=
    Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  have hMaj := cosine_equal_angle_majorization hd
    (fun i => Real.arccos (r i)) hθ
  simp_rw [hCos] at hMaj
  rw [prescribedMeanProfile_unsaturated r hS]
  exact sub_le_sub_right hMaj _

/-- After saturation the source profile never exceeds the scalar
    equal-angle endpoint value 1+cos(pi/d)^d. -/
theorem prescribed_profile_saturated_equal_angle
    {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hS : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    prescribedMeanProfile r ≤
      1 + Real.cos (Real.pi / (d : ℝ)) ^ d := by
  have hθ : ∀ i, 0 ≤ Real.arccos (r i) ∧
      Real.arccos (r i) ≤ Real.pi / 2 := by
    intro i
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (hr i).1⟩
  have hCos (i : Fin d) : Real.cos (Real.arccos (r i)) = r i :=
    Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  have hMaj := cosine_saturated_equal_angle_bound hd
    (fun i => Real.arccos (r i)) hθ hS
  simp_rw [hCos] at hMaj
  rw [prescribedMeanProfile_saturated r hS]
  simpa only [add_comm] using add_le_add_left hMaj 1

end CF.P01

#print axioms CF.P01.cosine_average_angle_in_first_quadrant
#print axioms CF.P01.cosine_saturated_equal_angle_bound
#print axioms CF.P01.prescribed_profile_unsaturated_equal_angle
#print axioms CF.P01.prescribed_profile_saturated_equal_angle
