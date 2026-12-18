import CF.P01.ScalarProfileReduction

/-!
# FORM P01 R86 — exact scalar reduction, including attainment

Together with the established global P01 prescribed profile, these
statements identify the universal d-dimensional optimization with
the single equal-angle family f_d(alpha)=cos(alpha)^d-cos(d*alpha)
on [0,pi/d]. The proof uses only AM-GM, Jensen, and the already
kernel-verified common fair-sign probability witness.

It does not claim uniqueness of the scalar maximizer, strict
growth of universal constants or whole-interval Chebyshev identity.
-/

namespace CF.P01

open MeasureTheory

/-- The fair-sign coupling realizes the scalar profile at every angle
    in the exact scalar optimization interval, for all d>=2. -/
theorem scalar_equal_angle_attained
    {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ)) :
    ∃ W : Fin d → Bool → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
      ‖factorizationDefect fairCoin W‖ =
        Real.cos α ^ d - Real.cos ((d : ℝ) * α) := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hαhalf : α ≤ Real.pi / 2 := by
    have hp : Real.pi / (d : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hdpos).2
      calc
        Real.pi = (Real.pi / 2) * 2 := by ring
        _ ≤ (Real.pi / 2) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
    exact hαπ.trans hp
  have hCos0 : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα0], hαhalf⟩
  let θ : Fin d → ℝ := fun _ => α
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => hα0
  have hc : ∀ i, 0 ≤ Real.cos (θ i) := fun i => hCos0
  have hsum : (∑ i : Fin d, θ i) = (d : ℝ) * α := by
    simp [θ, Finset.sum_const, nsmul_eq_mul]
  have hsumle : (∑ i : Fin d, θ i) ≤ Real.pi := by
    rw [hsum]
    have hmul := (le_div_iff₀ hdpos).1 hαπ
    nlinarith
  refine ⟨(fun i b => angularCommonSign θ b i), ?_, ?_, ?_⟩
  · intro i b
    exact angularCommonSign_norm_one θ b i
  · intro i
    rw [fairCoin_angular_marginal]
  · have hAtt := common_sign_profile_attained θ hθ0 hc hsumle
    have hProd : (∏ i : Fin d, Real.cos (θ i)) =
        Real.cos α ^ d := by
      simp [θ]
    rw [hsum, hProd] at hAtt
    exact hAtt

/-- The exact equal-angle reduction as two complementary source-level
    statements: every prescribed profile is dominated by a scalar
    candidate, and every scalar candidate is realized probabilistically. -/
theorem universal_scalar_reduction_sharp
    {d : ℕ} (hd : 2 ≤ d) :
    (∀ r : Fin d → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
        prescribedMeanProfile r ≤
          Real.cos α ^ d - Real.cos ((d : ℝ) * α)) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / (d : ℝ) →
      ∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
        ‖factorizationDefect fairCoin W‖ =
          Real.cos α ^ d - Real.cos ((d : ℝ) * α)) := by
  constructor
  · intro r hr
    exact prescribed_profile_dominated_by_scalar hd r hr
  · intro α hα0 hαπ
    exact scalar_equal_angle_attained hd α hα0 hαπ

end CF.P01

#print axioms CF.P01.scalar_equal_angle_attained
#print axioms CF.P01.universal_scalar_reduction_sharp
