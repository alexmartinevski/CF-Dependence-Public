import CF.P01.InductionSplit

/-!
# P01 R47: exact scalar angle step in the non-saturated induction

Source: P01 thm:profile, lines 140–150, the passage from
t <= R' - cos S' to a new angle phi=arccos(R'-t).
This is a purely analytic trigonometric step. There is no
finite-state search or approximate trigonometric evaluation.
-/

namespace CF.P01

/-- The induction budget bounds the newly introduced angle. -/
theorem profile_arccos_le_previous_angle
    (R t S : ℝ) (hS0 : 0 ≤ S) (hSπ : S ≤ Real.pi)
    (ht : t ≤ R - Real.cos S) :
    Real.arccos (R - t) ≤ S := by
  have hCos : Real.cos S ≤ R - t := by linarith
  calc
    Real.arccos (R - t) ≤ Real.arccos (Real.cos S) :=
      Real.arccos_le_arccos hCos
    _ = S := Real.arccos_cos hS0 hSπ

/-- The exact cosine addition identity in the induction step. -/
theorem profile_angle_addition_identity
    (R t θ φ : ℝ) (hφ : R - t = Real.cos φ) :
    Real.sin θ * Real.sin φ + Real.cos θ * t =
      R * Real.cos θ - Real.cos (θ + φ) := by
  have ht : t = R - Real.cos φ := by linarith
  rw [ht, Real.cos_add]
  ring

/-- Moving from phi to the larger total angle loses no sharpness
    while all angles remain in [0,pi]. -/
theorem profile_angle_final_comparison
    (R t θ φ total : ℝ)
    (hθ : 0 ≤ θ) (hφ : 0 ≤ φ)
    (htotal : total ≤ Real.pi) (hθφ : θ + φ ≤ total)
    (hcos : R - t = Real.cos φ) :
    Real.sin θ * Real.sin φ + Real.cos θ * t ≤
      R * Real.cos θ - Real.cos total := by
  rw [profile_angle_addition_identity R t θ φ hcos]
  have hCos : Real.cos total ≤ Real.cos (θ + φ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) htotal hθφ
  linarith

/-- Closed scalar upper bound from the P01 induction hypothesis.
    Assumptions express 0<=theta, 0<=S, theta+S<=pi,
    nonnegative t and the prior-dimensional defect budget. -/
theorem profile_unsaturated_scalar_step
    (R t θ S : ℝ) (hR : R ≤ 1) (ht0 : 0 ≤ t)
    (hθ0 : 0 ≤ θ) (hS0 : 0 ≤ S)
    (htotal : θ + S ≤ Real.pi)
    (hbudget : t ≤ R - Real.cos S) :
    Real.sin θ * Real.sqrt (1 - (R - t) ^ 2) +
        Real.cos θ * t ≤
      R * Real.cos θ - Real.cos (θ + S) := by
  have hSπ : S ≤ Real.pi := by linarith
  let φ : ℝ := Real.arccos (R - t)
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hφle : φ ≤ S :=
    profile_arccos_le_previous_angle R t S hS0 hSπ hbudget
  have hCosLower : -1 ≤ Real.cos S := Real.neg_one_le_cos S
  have hxlo : -1 ≤ R - t := by linarith
  have hxhi : R - t ≤ 1 := by linarith
  have hcos : R - t = Real.cos φ :=
    (Real.cos_arccos hxlo hxhi).symm
  have hθφ : θ + φ ≤ θ + S := by linarith
  have hFinal := profile_angle_final_comparison R t θ φ
    (θ + S) hθ0 hφ0 htotal hθφ hcos
  simpa only [φ, Real.sin_arccos] using hFinal

end CF.P01

#print axioms CF.P01.profile_arccos_le_previous_angle
#print axioms CF.P01.profile_angle_addition_identity
#print axioms CF.P01.profile_angle_final_comparison
#print axioms CF.P01.profile_unsaturated_scalar_step
