import CF.P01.RealVectorFourierBridge
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# P01 A19: zero Fourier defect and genuine independence

The literal Fourier supremum is compared with the Mathlib finite-family
characteristic-function theorem. Both Euclidean and source vector blocks
are used without moment conditions. Empty component dimensions are allowed.
-/

namespace CF.P01

open MeasureTheory ProbabilityTheory WithLp
open scoped Topology RealInnerProductSpace

private abbrev BlockSpace (m : Fin d → ℕ) (i : Fin d) : Type :=
  EuclideanSpace ℝ (Fin (m i))

private abbrev JointHilbertSpace (m : Fin d → ℕ) : Type :=
  PiLp 2 (fun i : Fin d => BlockSpace m i)

private noncomputable def blockLp
    {Ω : Type*} {d : ℕ} (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ) :
    (i : Fin d) → Ω → BlockSpace m i :=
  fun i ω => WithLp.toLp 2 (X i ω)

private theorem blockLp_measurable
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k)) (i : Fin d) :
    Measurable (blockLp m X i) := by
  exact (WithLp.measurable_toLp 2 (Fin (m i) → ℝ)).comp
    (measurable_pi_iff.mpr (hX i))

private theorem jointLp_measurable
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k)) :
    Measurable (fun ω => (WithLp.toLp 2 (fun i => blockLp m X i ω) :
      JointHilbertSpace m)) := by
  exact (WithLp.measurable_toLp 2 (∀ i : Fin d, BlockSpace m i)).comp
    (measurable_pi_iff.mpr (blockLp_measurable m X hX))

private theorem inner_joint_eq_phase
    {Ω : Type*} {d : ℕ} (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (ω : Ω) (t : JointHilbertSpace m) :
    inner ℝ (WithLp.toLp 2 (fun i => blockLp m X i ω) : JointHilbertSpace m) t =
      ∑ i : Fin d, realVectorBlockPhase m X (fun i k => t i k) i ω := by
  classical
  simp [PiLp.inner_apply, RCLike.inner_apply, realVectorBlockPhase,
    blockLp, mul_comm]

private theorem inner_block_eq_phase
    {Ω : Type*} {d : ℕ} (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (i : Fin d) (ω : Ω) (t : JointHilbertSpace m) :
    inner ℝ (blockLp m X i ω) (t i) =
      realVectorBlockPhase m X (fun i k => t i k) i ω := by
  classical
  simp [PiLp.inner_apply, RCLike.inner_apply, realVectorBlockPhase,
    blockLp, mul_comm]

theorem charFun_joint_eq_realVectorPhase
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (m : Fin d → ℕ) (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k))
    (t : JointHilbertSpace m) :
    charFun (μ.map (fun ω => (WithLp.toLp 2 (fun i => blockLp m X i ω) :
      JointHilbertSpace m))) t =
      ∫ ω, angularPhase (∑ i : Fin d,
        realVectorBlockPhase m X (fun i k => t i k) i ω) ∂μ := by
  rw [charFun_apply, integral_map]
  · apply integral_congr_ae
    filter_upwards with ω
    change Complex.exp ((inner ℝ
      (WithLp.toLp 2 (fun i => blockLp m X i ω) : JointHilbertSpace m)
      t : ℂ) * Complex.I) =
        angularPhase (∑ i : Fin d,
          realVectorBlockPhase m X (fun i k => t i k) i ω)
    rw [inner_joint_eq_phase]
    rfl
  · exact (jointLp_measurable m X hX).aemeasurable
  · fun_prop

theorem charFun_marginal_eq_realVectorPhase
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (m : Fin d → ℕ) (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k))
    (i : Fin d) (t : JointHilbertSpace m) :
    charFun (μ.map (blockLp m X i)) (t i) =
      ∫ ω, angularPhase (realVectorBlockPhase m X (fun j k => t j k) i ω) ∂μ := by
  rw [charFun_apply, integral_map]
  · apply integral_congr_ae
    filter_upwards with ω
    change Complex.exp ((inner ℝ (blockLp m X i ω) (t i) : ℂ) * Complex.I) =
      angularPhase (realVectorBlockPhase m X (fun j k => t j k) i ω)
    rw [inner_block_eq_phase]
    rfl
  · exact (blockLp_measurable m X hX i).aemeasurable
  · fun_prop

theorem charFun_factorization_iff_realVectorGap_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (m : Fin d → ℕ) (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k))
    (t : JointHilbertSpace m) :
    charFun (μ.map (fun ω => (WithLp.toLp 2 (fun i => blockLp m X i ω) :
      JointHilbertSpace m))) t =
      ∏ i : Fin d, charFun (μ.map (blockLp m X i)) (t i) ↔
      realVectorBlockFourierGap μ m X (fun i k => t i k) = 0 := by
  rw [charFun_joint_eq_realVectorPhase μ m X hX t]
  simp_rw [charFun_marginal_eq_realVectorPhase μ m X hX]
  rw [realVectorBlockFourierGap_eq_characteristic_difference]
  simp only [norm_eq_zero, sub_eq_zero]

theorem realVectorBlockFourierDependence_eq_zero_iff_all_gaps
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ) (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k)) :
    realVectorBlockFourierDependence μ m X = 0 ↔
      ∀ t : (i : Fin d) → Fin (m i) → ℝ,
        realVectorBlockFourierGap μ m X t = 0 := by
  have hB : BddAbove (Set.range (realVectorBlockFourierGap μ m X)) := by
    refine ⟨sharpScalarConstant d, ?_⟩
    rintro v ⟨t, rfl⟩
    exact realVectorBlockFourierGap_le_sharpScalarConstant μ hd m X hX t
  constructor
  · intro hzero t
    have hle : realVectorBlockFourierGap μ m X t ≤
        realVectorBlockFourierDependence μ m X :=
      le_csSup hB ⟨t, rfl⟩
    have hn : 0 ≤ realVectorBlockFourierGap μ m X t := norm_nonneg _
    exact le_antisymm (by simpa only [hzero] using hle) hn
  · intro hzero
    have hfun : (realVectorBlockFourierGap μ m X) = fun _ => (0 : ℝ) := by
      funext t
      exact hzero t
    unfold realVectorBlockFourierDependence
    rw [hfun]
    simp

theorem realVectorBlockFourierDependence_eq_zero_iff_hilbert_indep
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ) (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k)) :
    realVectorBlockFourierDependence μ m X = 0 ↔
      ProbabilityTheory.iIndepFun (blockLp m X) μ := by
  rw [realVectorBlockFourierDependence_eq_zero_iff_all_gaps μ hd m X hX]
  have hcf := ProbabilityTheory.iIndepFun_iff_charFun_pi
    (P := μ) (X := blockLp m X)
    (fun i => (blockLp_measurable m X hX i).aemeasurable)
  constructor
  · intro hzero
    apply hcf.mpr
    intro t
    apply (charFun_factorization_iff_realVectorGap_zero μ m X hX t).2
    exact hzero (fun i k => t i k)
  · intro hind t
    let U : JointHilbertSpace m :=
      WithLp.toLp 2 (fun i => (WithLp.toLp 2 (t i) : BlockSpace m i))
    have hfact := hcf.mp hind U
    have hgap := (charFun_factorization_iff_realVectorGap_zero μ m X hX U).1 hfact
    simpa [U] using hgap

theorem realVectorBlockFourierDependence_eq_zero_iff_independent
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ) (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k)) :
    realVectorBlockFourierDependence μ m X = 0 ↔
      ProbabilityTheory.iIndepFun X μ := by
  have hind : ProbabilityTheory.iIndepFun X μ ↔
      ProbabilityTheory.iIndepFun (blockLp m X) μ := by
    constructor
    · intro h
      have hc := h.comp
        (fun i => (WithLp.toLp 2 :
          (Fin (m i) → ℝ) → BlockSpace m i))
        (fun i => WithLp.measurable_toLp 2 (Fin (m i) → ℝ))
      have hfun :
          (fun i => (WithLp.toLp 2 :
            (Fin (m i) → ℝ) → BlockSpace m i) ∘ X i) =
            blockLp m X := by
        funext i ω
        rfl
      rw [hfun] at hc
      exact hc
    · intro h
      have hc := h.comp
        (fun i => (WithLp.ofLp :
          BlockSpace m i → (Fin (m i) → ℝ)))
        (fun i => WithLp.measurable_ofLp 2 (Fin (m i) → ℝ))
      have hfun :
          (fun i => (WithLp.ofLp :
            BlockSpace m i → (Fin (m i) → ℝ)) ∘ blockLp m X i) =
            X := by
        funext i ω
        rfl
      rw [hfun] at hc
      exact hc
  exact (realVectorBlockFourierDependence_eq_zero_iff_hilbert_indep μ hd m X hX).trans
    hind.symm

end CF.P01

#print axioms CF.P01.realVectorBlockFourierDependence_eq_zero_iff_independent
