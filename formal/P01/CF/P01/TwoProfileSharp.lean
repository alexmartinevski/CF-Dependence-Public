import CF.P01.TwoProfileUpper

/-!
# P01 R45: exact sharp two-coordinate theorem

The upper bound holds on every probability space and for every
measurable unit-disk coupling. The lower bound is attained by an
explicit common-sign Bernoulli probability measure.

These two statements jointly establish the source P01 formula in
dimension two, without an independence hypothesis or enumeration.
The general-dimensional angular theorem is separate.
-/

namespace CF.P01

open MeasureTheory

/-- A complete d=2 sharpness assertion: every admissible coupling
    satisfies the claimed bound, and an actual unit-circle-valued
    two-atom coupling with those same two mean moduli attains it. -/
theorem two_prescribed_profile_sharp
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin 2 → Ω → ℂ)
    (r s : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hZ0 : Measurable (Z 0)) (hZ1 : Measurable (Z 1))
    (hB0 : ∀ᵐ ω ∂μ, ‖Z 0 ω‖ ≤ 1)
    (hB1 : ∀ᵐ ω ∂μ, ‖Z 1 ω‖ ≤ 1)
    (hr : ‖∫ ω, Z 0 ω ∂μ‖ = r)
    (hs : ‖∫ ω, Z 1 ω ∂μ‖ = s) :
    (‖factorizationDefect μ Z‖ ≤
        Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - s ^ 2)) ∧
    (∃ W : Fin 2 → Bool → ℂ,
      (∀ (j : Fin 2) (b : Bool), ‖W j b‖ = 1) ∧
      (∫ b, W 0 b ∂fairCoin) = (r : ℂ) ∧
      (∫ b, W 1 b ∂fairCoin) = (s : ℂ) ∧
      ‖factorizationDefect fairCoin W‖ =
        Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - s ^ 2)) := by
  constructor
  · exact two_prescribed_profile_upper μ Z r s
      hZ0 hZ1 hB0 hB1 hr hs
  · exact exists_two_prescribed_witness r s hr0 hr1 hs0 hs1

end CF.P01

#print axioms CF.P01.two_prescribed_profile_sharp
