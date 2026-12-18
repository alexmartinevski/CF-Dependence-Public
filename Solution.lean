module

public import Mathlib
public import CF.P01.Core

/-!
# Sharp bounds for characteristic-function factorization

Three claims from Alexandr Martinevski, *A sharp universal profile for
multivariate characteristic-function factorization*, v3, DOI 10.5281/zenodo.24300033.
The first concerns the complex product defect at prescribed mean moduli.
The second and third concern the optimal universal Fourier constant.
All spaces below carry probability measures. Coordinates can be dependent.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace P01Palomar

/-- Fix the moduli of the complex means in the closed unit disk. The difference
between the mean of the product and the product of the means has modulus at most
M. The bound is attained with a fair coin while the total angle S is at most π,
and with a finite law of constant product −1 once S reaches π. Both attainment
claims include the boundary. The attaining laws need not use the original space. -/
public theorem sharp_profile {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    let S := ∑ i : Fin d, Real.arccos (r i)
    let M := (∏ i : Fin d, r i) - Real.cos (min S Real.pi)
    let coin := bernoulliMeasure true false
      (⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ : unitInterval)
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : Fin d → Ω → ℂ),
      (∀ i, Measurable (Z i)) →
      (∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) →
      (∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i) →
      ‖(∫ ω, ∏ i : Fin d, Z i ω ∂μ) - ∏ i : Fin d, (∫ ω, Z i ω ∂μ)‖ ≤ M) ∧
    (S ≤ Real.pi →
      ∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂coin) = (r i : ℂ)) ∧
        ‖(∫ b, ∏ i : Fin d, W i b ∂coin) - ∏ i : Fin d, (∫ b, W i b ∂coin)‖ = M) ∧
    (Real.pi ≤ S →
      ∃ n : ℕ, ∃ ν : Measure (Fin n), ∃ W : Fin d → Fin n → ℂ,
        IsProbabilityMeasure ν ∧
        (∀ i k, ‖W i k‖ = 1) ∧
        (∀ k, (∏ i : Fin d, W i k) = (-1 : ℂ)) ∧
        (∀ i, (∫ k, W i k ∂ν) = (r i : ℂ)) ∧
        ‖(∫ k, ∏ i : Fin d, W i k ∂ν) - ∏ i : Fin d, (∫ k, W i k ∂ν)‖ = M) := by
  intro S M coin
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ μ _ Z hMeas hUnit hMean
    exact CF.P01.profile_global_prescribed_upper μ Z r hMeas hUnit hMean
  · intro hS
    obtain ⟨W, hUnit, hMean, hDef⟩ := CF.P01.profile_unsaturated_prescribed_witness r hr hS
    refine ⟨W, hUnit, hMean, ?_⟩
    exact hDef.trans (CF.P01.prescribedMeanProfile_unsaturated r hS).symm
  · intro hS
    obtain ⟨A⟩ := CF.P01.saturatedFinite_all_means r hr hS
    refine ⟨A.n, A.probabilityMeasure, (fun i k => A.atom k i), A.probabilityMeasure_prob,
      (fun i k => A.unit_norm k i), A.product_neg_one, A.probabilityMeasure_marginal, ?_⟩
    exact (A.probabilityMeasure_defect_norm (fun i => (hr i).1)).trans
      (CF.P01.prescribedMeanProfile_saturated r hS).symm

private theorem cosine_sup {d : ℕ} (hd : 2 ≤ d) :
    sSup ((fun α : ℝ => Real.cos α ^ d - Real.cos ((d : ℝ) * α)) ''
      Set.Icc (0 : ℝ) (Real.pi / (d : ℝ))) = CF.P01.sharpScalarConstant d := by
  obtain ⟨α, hα, hπ, hmax, _, _⟩ := CF.P01.scalar_max_quantitative_rate hd
  rw [CF.P01.sharpScalarConstant_eq_of_maximizer hd α hα hπ hmax]
  have hg : IsGreatest
      (CF.P01.scalarAngleValue d '' Set.Icc (0 : ℝ) (Real.pi / (d : ℝ)))
      (CF.P01.scalarAngleValue d α) := by
    refine ⟨⟨α, ⟨hα, hπ⟩, rfl⟩, ?_⟩
    rintro y ⟨β, hβ, rfl⟩
    exact hmax β hβ.1 hβ.2
  exact hg.isLUB.csSup_eq hg.nonempty

/-- For d measurable real vector blocks with arbitrary finite dimensions m i,
take the supremum over all frequency vectors of the absolute difference between
the joint characteristic function and the product of the marginal ones. It is
bounded by C, the supremum of a one-variable cosine gap on [0, π/d]. Even real
scalar coordinates on a fair coin space attain C. No moments are assumed. -/
public theorem sharp_fourier {d : ℕ} (hd : 2 ≤ d) :
    let C := sSup ((fun α : ℝ => Real.cos α ^ d - Real.cos ((d : ℝ) * α)) ''
      Set.Icc (0 : ℝ) (Real.pi / (d : ℝ)))
    let coin := bernoulliMeasure true false
      (⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ : unitInterval)
    let e := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (m : Fin d → ℕ) (X : (i : Fin d) → Ω → Fin (m i) → ℝ),
      (∀ i k, Measurable (fun ω => X i ω k)) →
      sSup (Set.range (fun t : (i : Fin d) → Fin (m i) → ℝ =>
        let Z := fun (i : Fin d) (ω : Ω) => e (∑ k : Fin (m i), t i k * X i ω k)
        ‖(∫ ω, ∏ i : Fin d, Z i ω ∂μ) - ∏ i : Fin d, (∫ ω, Z i ω ∂μ)‖)) ≤ C) ∧
    (∃ X : Fin d → Bool → ℝ,
      (∀ i, Measurable (X i)) ∧
      sSup (Set.range (fun t : Fin d → ℝ =>
        let Z := fun (i : Fin d) (b : Bool) => e (t i * X i b)
        ‖(∫ b, ∏ i : Fin d, Z i b ∂coin) - ∏ i : Fin d, (∫ b, Z i b ∂coin)‖)) = C) := by
  intro C coin e
  have hc : C = CF.P01.sharpScalarConstant d := cosine_sup hd
  rw [hc]
  constructor
  · intro Ω _ μ _ m X hX
    exact CF.P01.realVectorBlockFourierDependence_le_sharpScalarConstant μ hd m X hX
  · exact CF.P01.realBlockFourierDependence_sharp_fair_sign hd

/-- The optimal constants increase strictly from dimension two onwards and
converge to two. The gap is bounded by π²/(2d) in every dimension d ≥ 2. -/
public theorem dimension_growth :
    let C := fun d : ℕ =>
      sSup ((fun α : ℝ => Real.cos α ^ d - Real.cos ((d : ℝ) * α)) ''
        Set.Icc (0 : ℝ) (Real.pi / (d : ℝ)))
    (∀ d : ℕ, 2 ≤ d →
      C d < C (d + 1) ∧ 0 ≤ 2 - C d ∧ 2 - C d ≤ Real.pi ^ 2 / (2 * (d : ℝ))) ∧
    Filter.Tendsto C Filter.atTop (nhds (2 : ℝ)) := by
  intro C
  have hc : ∀ d : ℕ, 2 ≤ d → C d = CF.P01.sharpScalarConstant d :=
    fun _ hd => cosine_sup hd
  constructor
  · intro d hd
    rw [hc d hd, hc (d + 1) (Nat.le.step hd)]
    exact ⟨CF.P01.sharpScalarConstant_strict_succ hd, CF.P01.sharpScalarConstant_rate hd⟩
  · apply CF.P01.sharpScalarConstant_tendsto_two.congr'
    exact Filter.eventually_atTop.mpr ⟨2, fun d hd => (hc d hd).symm⟩

end P01Palomar
