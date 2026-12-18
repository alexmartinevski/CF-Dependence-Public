import CF.P01.UniversalEqualAngle

/-!
# FORM P01 R85 — universal profile dominated by one equal angle

For every d>=2 and prescribed real mean moduli r_i in [0,1],
there is an angle alpha in [0,pi/d] for which the actual globally
verified profile is bounded by cos(alpha)^d-cos(d*alpha).

This folds the unsaturated and saturated cases into one scalar gate.
It is the analytic upper half of the source P01 universal C_d
reduction; a common-sign attaining scalar witness is a separate gate.
-/

namespace CF.P01

/-- Exact reduction to an equal angle: an existential finite-dimensional
    majorant without introducing a supremum over all probability spaces. -/
theorem prescribed_profile_dominated_by_scalar
    {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      prescribedMeanProfile r ≤
        Real.cos α ^ d - Real.cos ((d : ℝ) * α) := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  let S : ℝ := ∑ i : Fin d, Real.arccos (r i)
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun i hi => Real.arccos_nonneg _)
  by_cases hS : S ≤ Real.pi
  · let α : ℝ := S / (d : ℝ)
    refine ⟨α, ?_, ?_, ?_⟩
    · exact div_nonneg hSnonneg hdpos.le
    · exact div_le_div_of_nonneg_right hS hdpos.le
    · have hUnsat : prescribedMeanProfile r ≤
          Real.cos (S / (d : ℝ)) ^ d - Real.cos S :=
        prescribed_profile_unsaturated_equal_angle hdposNat r hr hS
      have hmul : (d : ℝ) * (S / (d : ℝ)) = S := by
        field_simp [ne_of_gt hdpos]
      simpa only [α, hmul] using hUnsat
  · have hSat : Real.pi ≤ S := le_of_not_ge hS
    refine ⟨Real.pi / (d : ℝ), ?_, le_rfl, ?_⟩
    · exact div_nonneg Real.pi_pos.le hdpos.le
    · have hBound : prescribedMeanProfile r ≤
          1 + Real.cos (Real.pi / (d : ℝ)) ^ d :=
        prescribed_profile_saturated_equal_angle hd r hr hSat
      have hmul : (d : ℝ) * (Real.pi / (d : ℝ)) = Real.pi := by
        field_simp [ne_of_gt hdpos]
      calc
        prescribedMeanProfile r ≤
            1 + Real.cos (Real.pi / (d : ℝ)) ^ d := hBound
        _ = Real.cos (Real.pi / (d : ℝ)) ^ d -
              Real.cos ((d : ℝ) * (Real.pi / (d : ℝ))) := by
            rw [hmul, Real.cos_pi]
            ring

end CF.P01

#print axioms CF.P01.prescribed_profile_dominated_by_scalar
