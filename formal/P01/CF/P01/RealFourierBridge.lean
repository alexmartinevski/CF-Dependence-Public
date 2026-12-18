import CF.P01.StrictDimensionGrowth

/-!
# FORM P01 R100 — Fourier dependence for real-valued random coordinates

This is the literal characteristic-function factorization defect, with
a supremum over all real frequency vectors, and no moment assumptions.
Measurability and modulus one are inherited from complex exponentials.
For vector-valued random blocks see the subsequent block bridge.

Scientific source: PAPERS/P01_CFPROFILE/main.tex,
SHA-256 abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

open MeasureTheory

theorem angularPhase_continuous : Continuous angularPhase := by
  change Continuous (fun t : ℝ =>
    Complex.exp ((t : ℂ) * Complex.I))
  exact Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul_const Complex.I)

theorem angularPhase_norm_one (u : ℝ) :
    ‖angularPhase u‖ = 1 := by
  simp [angularPhase, Complex.norm_exp]

/-- Fourier factorization defect at a specified real frequency vector. -/
noncomputable def realBlockFourierGap
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) (t : Fin d → ℝ) : ℝ :=
  ‖factorizationDefect μ
    (fun i ω => angularPhase (t i * X i ω))‖

theorem realBlockFourierGap_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (t : Fin d → ℝ) :
    realBlockFourierGap μ X t ≤ sharpScalarConstant d := by
  let Z : Fin d → Ω → ℂ :=
    fun i ω => angularPhase (t i * X i ω)
  have hMeas : ∀ i, Measurable (Z i) := by
    intro i
    exact angularPhase_continuous.measurable.comp
      (measurable_const.mul (hX i))
  have hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1 := by
    intro i
    exact Filter.Eventually.of_forall (fun ω => by
      change ‖angularPhase (t i * X i ω)‖ ≤ 1
      exact le_of_eq (angularPhase_norm_one _))
  let r : Fin d → ℝ := fun i => ‖∫ ω, Z i ω ∂μ‖
  have hInt : ∀ i, Integrable (Z i) μ := by
    intro i
    exact unitDisk_integrable μ (Z i) (hMeas i) (hUnit i)
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    exact ⟨norm_nonneg _,
      complex_mean_norm_le_one μ (Z i) (hInt i) (hUnit i)⟩
  have hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i := by
    intro i
    rfl
  have hUpper : ‖factorizationDefect μ Z‖ ≤
      prescribedMeanProfile r :=
    profile_global_prescribed_upper μ Z r hMeas hUnit hMean
  change ‖factorizationDefect μ Z‖ ≤ sharpScalarConstant d
  exact hUpper.trans
    (prescribed_profile_le_sharpScalarConstant hd r hr)

/-- Characteristic-function dependence for real-valued blocks. -/
noncomputable def realBlockFourierDependence
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) : ℝ :=
  sSup (Set.range (realBlockFourierGap μ X))

/-- The sharp P01 bound holds uniformly over all frequencies. -/
theorem realBlockFourierDependence_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    realBlockFourierDependence μ X ≤ sharpScalarConstant d := by
  unfold realBlockFourierDependence
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨t, rfl⟩
  exact realBlockFourierGap_le_sharpScalarConstant μ hd X hX t

end CF.P01

#print axioms CF.P01.angularPhase_continuous
#print axioms CF.P01.angularPhase_norm_one
#print axioms CF.P01.realBlockFourierGap_le_sharpScalarConstant
#print axioms CF.P01.realBlockFourierDependence_le_sharpScalarConstant
