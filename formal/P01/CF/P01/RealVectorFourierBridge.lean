import CF.P01.RealFourierSharp

/-!
# FORM P01 R102 — genuine vector-block Fourier dependence

The source P01 uses random blocks X_i in R^(m_i) with independent
integer coordinate dimensions. The Fourier exponent is the exact finite
dot product sum_k t_i,k X_i,k. There are no moment or density hypotheses.

The sharpness gate is inherited from the dimension-one embedding,
which is itself an admissible special case of the vector-block source.
Scientific source P01/main.tex SHA-256:
abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

open MeasureTheory

/-- Euclidean frequency pairing on a dependent finite-dimensional block. -/
noncomputable def realVectorBlockPhase
    {Ω : Type*} {d : ℕ}
    (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (t : (i : Fin d) → Fin (m i) → ℝ)
    (i : Fin d) (ω : Ω) : ℝ :=
  ∑ k : Fin (m i), t i k * X i ω k

/-- The fixed-frequency characteristic-function factorization gap for
    genuinely vector-valued blocks. -/
noncomputable def realVectorBlockFourierGap
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (t : (i : Fin d) → Fin (m i) → ℝ) : ℝ :=
  ‖factorizationDefect μ (fun i ω =>
    angularPhase (realVectorBlockPhase m X t i ω))‖

/-- Explicit source form: the joint characteristic function minus
    the product of the marginal characteristic functions. -/
theorem realVectorBlockFourierGap_eq_characteristic_difference
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (t : (i : Fin d) → Fin (m i) → ℝ) :
    realVectorBlockFourierGap μ m X t =
      ‖(∫ ω, angularPhase
            (∑ i : Fin d, realVectorBlockPhase m X t i ω) ∂μ)
        - ∏ i : Fin d,
            (∫ ω, angularPhase (realVectorBlockPhase m X t i ω) ∂μ)‖ := by
  unfold realVectorBlockFourierGap factorizationDefect
  simp_rw [angularPhase_prod]

theorem realVectorBlockFourierGap_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k))
    (t : (i : Fin d) → Fin (m i) → ℝ) :
    realVectorBlockFourierGap μ m X t ≤ sharpScalarConstant d := by
  let Y : Fin d → Ω → ℝ :=
    fun i ω => realVectorBlockPhase m X t i ω
  have hY : ∀ i, Measurable (Y i) := by
    intro i
    change Measurable (fun ω : Ω => ∑ k : Fin (m i), t i k * X i ω k)
    exact Finset.measurable_sum _ (fun k _ =>
      measurable_const.mul (hX i k))
  have hScalar := realBlockFourierGap_le_sharpScalarConstant
    μ hd Y hY (fun _ => 1)
  simpa [realBlockFourierGap, realVectorBlockFourierGap,
    Y, one_mul] using hScalar

/-- Source supremum over all vector frequencies. -/
noncomputable def realVectorBlockFourierDependence
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ) : ℝ :=
  sSup (Set.range (realVectorBlockFourierGap μ m X))

/-- Uniform characteristic-function bound for arbitrary finite vector
    block dimensions, arbitrary dependence and no moment assumptions. -/
theorem realVectorBlockFourierDependence_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k)) :
    realVectorBlockFourierDependence μ m X ≤ sharpScalarConstant d := by
  unfold realVectorBlockFourierDependence
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨t, rfl⟩
  exact realVectorBlockFourierGap_le_sharpScalarConstant
    μ hd m X hX t

/-- The dimension-one block embedding preserves every Fourier gap. -/
theorem realBlockFourierGap_eq_vectorOne
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (X : Fin d → Ω → ℝ) (t : Fin d → ℝ) :
    realBlockFourierGap μ X t =
      realVectorBlockFourierGap μ (fun _ : Fin d => 1)
        (fun i ω (_ : Fin 1) => X i ω)
        (fun i (_ : Fin 1) => t i) := by
  simp [realBlockFourierGap, realVectorBlockFourierGap,
    realVectorBlockPhase, Fin.sum_univ_one]

/-- Real scalar blocks embed isometrically into real one-dimensional
    vector blocks at the level of the complete Fourier supremum. -/
theorem realBlockFourierDependence_eq_vectorOne
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    realBlockFourierDependence μ X =
      realVectorBlockFourierDependence μ (fun _ : Fin d => 1)
        (fun i ω (_ : Fin 1) => X i ω) := by
  let Y : (i : Fin d) → Ω → Fin 1 → ℝ :=
    fun i ω _ => X i ω
  have hY : ∀ i k, Measurable (fun ω => Y i ω k) :=
    fun i k => hX i
  have hBoundScalar :
      BddAbove (Set.range (realBlockFourierGap μ X)) := by
    refine ⟨sharpScalarConstant d, ?_⟩
    rintro v ⟨t, rfl⟩
    exact realBlockFourierGap_le_sharpScalarConstant μ hd X hX t
  have hBoundVector :
      BddAbove (Set.range
        (realVectorBlockFourierGap μ (fun _ : Fin d => 1) Y)) := by
    refine ⟨sharpScalarConstant d, ?_⟩
    rintro v ⟨t, rfl⟩
    exact realVectorBlockFourierGap_le_sharpScalarConstant
      μ hd (fun _ : Fin d => 1) Y hY t
  apply le_antisymm
  · unfold realBlockFourierDependence
    apply csSup_le (Set.range_nonempty _)
    rintro v ⟨t, rfl⟩
    have ht :
        realBlockFourierGap μ X t =
          realVectorBlockFourierGap μ (fun _ : Fin d => 1)
            Y (fun i (_ : Fin 1) => t i) := by
      simpa only [Y] using realBlockFourierGap_eq_vectorOne μ X t
    rw [ht]
    unfold realVectorBlockFourierDependence
    exact le_csSup hBoundVector ⟨(fun i (_ : Fin 1) => t i), rfl⟩
  · unfold realVectorBlockFourierDependence
    apply csSup_le (Set.range_nonempty _)
    rintro v ⟨t, rfl⟩
    let u : Fin d → ℝ := fun i => t i 0
    have hT (i : Fin d) (k : Fin 1) : t i k = t i 0 := by
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk]
    have ht :
        realVectorBlockFourierGap μ (fun _ : Fin d => 1) Y t =
          realBlockFourierGap μ X u := by
      simp [realVectorBlockFourierGap, realBlockFourierGap,
        realVectorBlockPhase, Y, u, Fin.sum_univ_one, hT]
    rw [ht]
    unfold realBlockFourierDependence
    exact le_csSup hBoundScalar ⟨u, rfl⟩

/-- Sharpness for the original vector-block problem:
    one-dimensional real fair signs already reach the universal bound. -/
theorem realVectorBlockFourierDependence_sharp_fair_sign
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ X : (i : Fin d) → Bool → Fin 1 → ℝ,
      (∀ i k, Measurable (fun ω => X i ω k)) ∧
      realVectorBlockFourierDependence fairCoin (fun _ : Fin d => 1) X =
        sharpScalarConstant d := by
  obtain ⟨X, hX, hSharp⟩ := realBlockFourierDependence_sharp_fair_sign hd
  refine ⟨(fun i b (_ : Fin 1) => X i b), ?_, ?_⟩
  · intro i k
    exact hX i
  · rw [← realBlockFourierDependence_eq_vectorOne fairCoin hd X hX]
    exact hSharp

end CF.P01

#print axioms CF.P01.realVectorBlockFourierGap_eq_characteristic_difference
#print axioms CF.P01.realVectorBlockFourierGap_le_sharpScalarConstant
#print axioms CF.P01.realVectorBlockFourierDependence_le_sharpScalarConstant
#print axioms CF.P01.realBlockFourierGap_eq_vectorOne
#print axioms CF.P01.realBlockFourierDependence_eq_vectorOne
#print axioms CF.P01.realVectorBlockFourierDependence_sharp_fair_sign
