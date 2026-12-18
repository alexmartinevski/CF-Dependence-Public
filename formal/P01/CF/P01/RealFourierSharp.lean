import CF.P01.RealFourierBridge

/-!
# FORM P01 R101 — real fair signs attain the universal Fourier constant

For every integer d >= 2 a common uniform sign is an actual real-valued
joint distribution reaching the global Fourier supremum. The proof
identifies its Fourier phases with the previously checked angular
common-sign coupling, and uses the actual supremum theorem.
-/

namespace CF.P01

open MeasureTheory

/-- The P01 fair-sign Bernoulli distribution is a probability measure. -/
instance fairCoin_isProbabilityMeasure : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

theorem realBlockFourierDependence_sharp_fair_sign
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ X : Fin d → Bool → ℝ,
      (∀ i, Measurable (X i)) ∧
      realBlockFourierDependence fairCoin X =
        sharpScalarConstant d := by
  obtain ⟨α, hα0, hαπ, hMax, _, _⟩ :=
    scalar_max_quantitative_rate hd
  let X : Fin d → Bool → ℝ :=
    fun _ b => if b then 1 else -1
  let t : Fin d → ℝ := fun _ => α
  let θ : Fin d → ℝ := fun _ => α
  have hX : ∀ i, Measurable (X i) := by
    intro i
    exact measurable_of_finite (X i)
  have hdim : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hαhalf : α ≤ Real.pi / 2 := by
    have hFrac : Real.pi / (d : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hdim).2
      calc
        Real.pi = (Real.pi / 2) * 2 := by ring
        _ ≤ (Real.pi / 2) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
    exact hαπ.trans hFrac
  have hcos : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hα0], hαhalf⟩
  have hθ0 : ∀ i, 0 ≤ θ i := fun _ => hα0
  have hθcos : ∀ i, 0 ≤ Real.cos (θ i) := fun _ => hcos
  have hSum :
      (∑ i : Fin d, θ i) = (d : ℝ) * α := by
    simp [θ, Finset.sum_const, nsmul_eq_mul]
  have hProd :
      (∏ i : Fin d, Real.cos (θ i)) =
        Real.cos α ^ d := by simp [θ]
  have hSumLe : (∑ i : Fin d, θ i) ≤ Real.pi := by
    rw [hSum]
    have h := (le_div_iff₀ hdim).1 hαπ
    nlinarith
  have hAtt :=
    common_sign_profile_attained θ hθ0 hθcos hSumLe
  have hAtt' :
      ‖factorizationDefect fairCoin
          (fun i b => angularCommonSign θ b i)‖ =
        scalarAngleValue d α := by
    rw [hSum, hProd] at hAtt
    exact hAtt
  have hPhaseEq :
      (fun i b => angularPhase (t i * X i b)) =
        (fun i b => angularCommonSign θ b i) := by
    funext i b
    cases b <;> simp [X, t, θ, angularCommonSign]
  have hFrequency :
      realBlockFourierGap fairCoin X t = scalarAngleValue d α := by
    unfold realBlockFourierGap
    rw [hPhaseEq]
    exact hAtt'
  have hEq := sharpScalarConstant_eq_of_maximizer
    hd α hα0 hαπ hMax
  have hBounded :
      BddAbove (Set.range (realBlockFourierGap fairCoin X)) := by
    refine ⟨sharpScalarConstant d, ?_⟩
    rintro v ⟨t', rfl⟩
    exact realBlockFourierGap_le_sharpScalarConstant
      fairCoin hd X hX t'
  have hLower :
      sharpScalarConstant d ≤ realBlockFourierDependence fairCoin X := by
    calc
      sharpScalarConstant d =
          realBlockFourierGap fairCoin X t :=
        hEq.trans hFrequency.symm
      _ ≤ realBlockFourierDependence fairCoin X := by
        unfold realBlockFourierDependence
        exact le_csSup hBounded ⟨t, rfl⟩
  have hUpper :=
    realBlockFourierDependence_le_sharpScalarConstant
      fairCoin hd X hX
  exact ⟨X, hX, le_antisymm hUpper hLower⟩

end CF.P01

#print axioms CF.P01.realBlockFourierDependence_sharp_fair_sign
