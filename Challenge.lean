module

public import Mathlib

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
  sorry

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
  sorry

/-- The optimal constants increase strictly from dimension two onwards and
converge to two. The gap is bounded by π²/(2d) in every dimension d ≥ 2. -/
public theorem dimension_growth :
    let C := fun d : ℕ =>
      sSup ((fun α : ℝ => Real.cos α ^ d - Real.cos ((d : ℝ) * α)) ''
        Set.Icc (0 : ℝ) (Real.pi / (d : ℝ)))
    (∀ d : ℕ, 2 ≤ d →
      C d < C (d + 1) ∧ 0 ≤ 2 - C d ∧ 2 - C d ≤ Real.pi ^ 2 / (2 * (d : ℝ))) ∧
    Filter.Tendsto C Filter.atTop (nhds (2 : ℝ)) := by
  sorry

end P01Palomar
