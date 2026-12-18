import CF.P01.ProbabilityInductionStep

/-!
# P01 R50 — measurable finite products stay inside the complex unit disk

The product of any finite family of (possibly dependent) measurable
unit-disk-valued random variables remains measurable, bounded by one,
and integrable. This is the exact analytic closure needed to apply
the one-step covariance inequality to the product of previous
coordinates in the general-dimensional induction.

The proof uses induction on a finite product, not exhaustive search.
-/

namespace CF.P01

open MeasureTheory

/-- The measurable product of any finite set of coordinates. -/
theorem measurable_finite_complex_product
    {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (Z : ι → Ω → ℂ)
    (hZ : ∀ i ∈ s, Measurable (Z i)) :
    Measurable (fun ω => ∏ i ∈ s, Z i ω) :=
  s.measurable_prod hZ

/-- A product of finitely many unit-disk-valued coordinates remains
    in the closed unit disk almost surely, without independence. -/
theorem finite_complex_product_unitDisk
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι)
    (Z : ι → Ω → ℂ)
    (hB : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ∀ᵐ ω ∂μ, ‖∏ i ∈ s, Z i ω‖ ≤ 1 := by
  classical
  have hAll : ∀ u : Finset ι,
      (∀ i ∈ u, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) →
      (∀ᵐ ω ∂μ, ‖∏ i ∈ u, Z i ω‖ ≤ 1) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert a u hnot ih =>
        intro hb
        have ha : ∀ᵐ ω ∂μ, ‖Z a ω‖ ≤ 1 :=
          hb a (Finset.mem_insert_self a u)
        have hu : ∀ i ∈ u, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1 :=
          fun i hi => hb i (Finset.mem_insert_of_mem hi)
        filter_upwards [ha, ih hu] with ω haω huω
        rw [Finset.prod_insert hnot, norm_mul]
        calc
          ‖Z a ω‖ * ‖∏ i ∈ u, Z i ω‖ ≤ (1 : ℝ) * 1 :=
            mul_le_mul haω huω (norm_nonneg _) (by norm_num)
          _ = 1 := by ring
  exact hAll s hB

/-- The finite product is integrable on every probability space. -/
theorem finite_complex_product_integrable
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (Z : ι → Ω → ℂ)
    (hZ : ∀ i ∈ s, Measurable (Z i))
    (hB : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    Integrable (fun ω => ∏ i ∈ s, Z i ω) μ :=
  unitDisk_integrable μ (fun ω => ∏ i ∈ s, Z i ω)
    (measurable_finite_complex_product s Z hZ)
    (finite_complex_product_unitDisk μ s Z hB)

/-- The mean of any finite unit-disk product also lies in that disk. -/
theorem finite_complex_product_mean_norm_le_one
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (Z : ι → Ω → ℂ)
    (hZ : ∀ i ∈ s, Measurable (Z i))
    (hB : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖∫ ω, ∏ i ∈ s, Z i ω ∂μ‖ ≤ 1 := by
  exact complex_mean_norm_le_one μ
    (fun ω => ∏ i ∈ s, Z i ω)
    (finite_complex_product_integrable μ s Z hZ hB)
    (finite_complex_product_unitDisk μ s Z hB)

/-- Exact extraction of one coordinate from a finite product. -/
theorem finite_complex_product_insert
    {Ω ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι) (ha : a ∉ s)
    (Z : ι → Ω → ℂ) (ω : Ω) :
    (∏ i ∈ insert a s, Z i ω) =
      (∏ i ∈ s, Z i ω) * Z a ω := by
  rw [Finset.prod_insert ha]
  ring

end CF.P01

#print axioms CF.P01.measurable_finite_complex_product
#print axioms CF.P01.finite_complex_product_unitDisk
#print axioms CF.P01.finite_complex_product_integrable
#print axioms CF.P01.finite_complex_product_mean_norm_le_one
#print axioms CF.P01.finite_complex_product_insert
