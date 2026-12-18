import CF.P01.RealPrescribedWalshRounding
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Measure-level Walsh rounding on an arbitrary probability space.
The resulting genuine finite PMF preserves every squarefree moment.
Bounds need hold only almost everywhere; dimension zero is included. -/
open MeasureTheory
namespace CF.P01.RealPrescribedWalshRounding
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

theorem bitWeight_measurable (X : Ω → ℝ) (hX : Measurable X) (b : Bool) :
    Measurable (fun ω => bitWeight (X ω) b) := by
  cases b
  · exact (measurable_const.add hX).div_const 2
  · exact (measurable_const.sub hX).div_const 2

theorem signWeight_measurable (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (s : Fin d → Bool) :
    Measurable (fun ω => signWeight (fun i => X i ω) s) := by
  exact Finset.measurable_prod Finset.univ (fun i _ => bitWeight_measurable _ (hX i) _)

theorem signWeight_le_one (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (s : Fin d → Bool) : signWeight x s ≤ 1 := by
  have h := Finset.single_le_sum (fun t _ => signWeight_nonneg x hx t) (Finset.mem_univ s)
  rwa [signWeight_sum] at h

theorem signWeight_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) (s : Fin d → Bool) :
    Integrable (fun ω => signWeight (fun i => X i ω) s) μ := by
  apply (integrable_const (1 : ℝ)).mono' (signWeight_measurable X hX s).aestronglyMeasurable
  filter_upwards [ae_all_iff.mpr hB] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (signWeight_nonneg _ hω s)]
  exact signWeight_le_one _ hω s

def roundedMass (μ : Measure Ω) (X : Fin d → Ω → ℝ) (s : Fin d → Bool) : ℝ :=
  ∫ ω, signWeight (fun i => X i ω) s ∂μ

theorem roundedMass_nonneg (μ : Measure Ω) (X : Fin d → Ω → ℝ)
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) (s : Fin d → Bool) :
    0 ≤ roundedMass μ X s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_all_iff.mpr hB] with ω hω
  exact signWeight_nonneg _ hω s

theorem roundedMass_sum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) :
    (∑ s, roundedMass μ X s) = 1 := by
  unfold roundedMass
  rw [← integral_finsetSum Finset.univ (fun s _ => signWeight_integrable μ X hX hB s)]
  simp only [signWeight_sum]
  simp

theorem roundedMass_subset_moment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) (A : Finset (Fin d)) :
    (∑ s, roundedMass μ X s * ∏ i ∈ A, bitSign (s i)) =
      ∫ ω, ∏ i ∈ A, X i ω ∂μ := by
  classical
  unfold roundedMass
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ
    (fun s _ => (signWeight_integrable μ X hX hB s).mul_const (∏ i ∈ A, bitSign (s i)))]
  simp only [signWeight_subset_moment]

def roundedPMF (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) : PMF (Fin d → Bool) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (roundedMass μ X s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => roundedMass_nonneg μ X hB s),
      roundedMass_sum μ X hX hB]
    simp)

theorem roundedPMF_toReal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) (s : Fin d → Bool) :
    (roundedPMF μ X hX hB s).toReal = roundedMass μ X s := by
  exact ENNReal.toReal_ofReal (roundedMass_nonneg μ X hB s)

theorem roundedPMF_subset_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) (A : Finset (Fin d)) :
    (∫ s, ∏ i ∈ A, bitSign (s i) ∂(roundedPMF μ X hX hB).toMeasure) =
      ∫ ω, ∏ i ∈ A, X i ω ∂μ := by
  classical
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, roundedPMF_toReal]
  exact roundedMass_subset_moment μ X hX hB A

theorem roundedPMF_marginal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) (i : Fin d) :
    (∫ s, bitSign (s i) ∂(roundedPMF μ X hX hB).toMeasure) = ∫ ω, X i ω ∂μ := by
  simpa using roundedPMF_subset_integral μ X hX hB {i}

theorem roundedPMF_joint (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin d → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) :
    (∫ s, ∏ i, bitSign (s i) ∂(roundedPMF μ X hX hB).toMeasure) =
      ∫ ω, ∏ i, X i ω ∂μ := by
  exact roundedPMF_subset_integral μ X hX hB Finset.univ

end
end CF.P01.RealPrescribedWalshRounding
#print axioms CF.P01.RealPrescribedWalshRounding.roundedPMF_subset_integral
