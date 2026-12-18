import CF.P01.SaturationFiniteProbability

/-!
# P01 R73: sharp saturated characteristic-function profile

The nonnegative finite atomic probability measures constructed in R72
have exactly the prescribed marginal means and product -1 pointwise.
Their factorization defect therefore has modulus 1+prod r_i.
Together with the already verified universal triangle upper bound,
this yields the exact saturated P01 profile for all finite d.

The source's nonsaturated profile is verified separately in R55.
An independent source-to-Lean semantic audit is still required.
-/

namespace CF.P01

open MeasureTheory

/-- A finite saturated atomic law attains the upper bound exactly. -/
theorem SaturatedFiniteWitness.probabilityMeasure_defect_norm
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r)
    (hr : ∀ i, 0 ≤ r i) :
    ‖factorizationDefect A.probabilityMeasure
      (fun i k => A.atom k i)‖ =
        1 + (∏ i : Fin d, r i) := by
  have hR : 0 ≤ (∏ i : Fin d, r i) :=
    Finset.prod_nonneg (fun i _ => hr i)
  have hDefect :
      factorizationDefect A.probabilityMeasure
        (fun i k => A.atom k i) =
          (-1 : ℂ) - (((∏ i : Fin d, r i) : ℝ) : ℂ) := by
    unfold factorizationDefect
    rw [A.probabilityMeasure_joint]
    simp_rw [A.probabilityMeasure_marginal]
    norm_cast
  rw [hDefect]
  have hEq :
      (-1 : ℂ) - (((∏ i : Fin d, r i) : ℝ) : ℂ) =
        -(((1 + ∏ i : Fin d, r i : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hEq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (by linarith)

/-- The entire saturated upper bound for arbitrary dependent
    measurable unit-disk coordinates, with an actual finite
    probability measure attaining it at the same prescribed means. -/
theorem profile_saturated_prescribed_sharp
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    (‖factorizationDefect μ Z‖ ≤
        1 + ∏ i : Fin d, r i) ∧
    (∃ n : ℕ, ∃ ν : Measure (Fin n),
      ∃ W : Fin d → Fin n → ℂ,
      IsProbabilityMeasure ν ∧
      (∀ i k, ‖W i k‖ = 1) ∧
      (∀ k, (∏ i : Fin d, W i k) = (-1 : ℂ)) ∧
      (∀ i, (∫ k, W i k ∂ν) = (r i : ℂ)) ∧
      ‖factorizationDefect ν W‖ =
        1 + ∏ i : Fin d, r i) := by
  have hBound := profile_saturated_triangle_bound μ Z hMeas hUnit
  have hNorm :
      (∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖) =
        ∏ i : Fin d, r i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact hMean i
  constructor
  · simpa only [hNorm] using hBound
  · obtain ⟨A⟩ := saturatedFinite_all_means r hr hSat
    refine ⟨A.n, A.probabilityMeasure, (fun i k => A.atom k i),
      A.probabilityMeasure_prob, ?_, ?_, ?_, ?_⟩
    · intro i k
      exact A.unit_norm k i
    · intro k
      exact A.product_neg_one k
    · intro i
      exact A.probabilityMeasure_marginal i
    · exact A.probabilityMeasure_defect_norm (fun i => (hr i).1)

end CF.P01

#print axioms CF.P01.SaturatedFiniteWitness.probabilityMeasure_defect_norm
#print axioms CF.P01.profile_saturated_prescribed_sharp
