import CF.P01.RealIntervalLaw
import CF.P01.RealIntervalLimit
import CF.P01.RealIntervalParity

/-!
# P01 A16: the complete source real unit-interval proposition

The universal estimate, literal supremum, uniform one-negative-coordinate
extremizer and asymptotic limit are assembled without additional hypotheses.
The strong real/complex, cube, normalization, transport and parity interfaces
remain available in the supporting modules.
-/

open MeasureTheory Filter
open scoped Topology

universe u

namespace CF.P01

theorem source_real_unit_intervals {d : ℕ} (hd : 2 ≤ d) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin d → Ω → ℝ),
      (∀ j, Measurable (X j)) →
      (∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) →
      RealInterval.defect μ X ≤ RealInterval.constant d) ∧
    RealInterval.supremum d = RealInterval.constant d ∧
    IsProbabilityMeasure (RealInterval.witnessMeasure d (by omega)) ∧
    (∀ k : Fin d, RealInterval.witnessMeasure d (by omega) {k} =
      ENNReal.ofReal (1 / (d : ℝ))) ∧
    (∀ j : Fin d, Measurable (RealInterval.singleNegative j)) ∧
    (∀ j k : Fin d, |RealInterval.singleNegative j k| = 1) ∧
    (∀ k : Fin d,
      Finset.univ.filter (fun j : Fin d => RealInterval.singleNegative j k = -1) = {k}) ∧
    (∀ k : Fin d, (∏ j : Fin d, RealInterval.singleNegative j k) = -1) ∧
    (∀ j : Fin d,
      (∫ k, RealInterval.singleNegative j k ∂RealInterval.witnessMeasure d (by omega)) =
        1 - 2 / (d : ℝ)) ∧
    RealInterval.defect (RealInterval.witnessMeasure d (by omega))
      RealInterval.singleNegative = RealInterval.constant d ∧
    RealInterval.AdmissibleLaw d (RealInterval.witnessLaw d (by omega)) ∧
    RealInterval.defect (RealInterval.witnessLaw d (by omega)) (fun j x => x j) =
      RealInterval.constant d ∧
    Tendsto RealInterval.constant atTop (𝓝 (1 + Real.exp (-2))) := by
  refine ⟨?_, RealInterval.supremum_eq_constant hd,
    RealInterval.witnessMeasure_probability d (by omega),
    RealInterval.witnessMeasure_singleton d (by omega),
    RealInterval.singleNegative_measurable,
    RealInterval.singleNegative_abs,
    RealInterval.singleNegative_negative_coordinates,
    RealInterval.singleNegative_product,
    RealInterval.witness_marginal (by omega),
    RealInterval.witness_defect hd,
    RealInterval.witnessLaw_admissible (by omega),
    RealInterval.witnessLaw_defect hd,
    RealInterval.constant_tendsto⟩
  intro Ω _ μ _ X hX hB
  exact RealInterval.defect_le_constant μ hd X hX hB

#print axioms source_real_unit_intervals

end CF.P01
