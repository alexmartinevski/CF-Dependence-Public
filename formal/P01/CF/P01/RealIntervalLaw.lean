import CF.P01.RealIntervalProbability
import CF.P01.RealIntervalWitness

/-!
# P01 A16: joint laws and the literal sharp supremum

A measurable finite family on an arbitrary probability space is transported
to its joint law on the real coordinate space. All coordinate means and the
joint product mean are preserved. The one-negative-coordinate witness then
attains the actual supremum over the admissible probability laws.
-/

open MeasureTheory Set Filter

namespace CF.P01.RealInterval

/-- The joint vector of a finite family, with no change of coordinates. -/
def jointVector {Ω : Type*} {d : ℕ} (X : Fin d → Ω → ℝ) :
    Ω → (Fin d → ℝ) :=
  fun ω j => X j ω

/-- The actual joint law on a fixed coordinate space. -/
noncomputable def jointLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) : Measure (Fin d → ℝ) :=
  μ.map (jointVector X)

theorem measurable_jointVector {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : Fin d → Ω → ℝ) (hX : ∀ j, Measurable (X j)) :
    Measurable (jointVector X) := by
  exact measurable_pi_iff.mpr hX

theorem jointLaw_probability {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin d → Ω → ℝ) :
    IsProbabilityMeasure (jointLaw μ X) := by
  unfold jointLaw
  infer_instance

/-- Integration against the joint law is exactly integration of the joint
vector; the theorem does not add an integrability hypothesis. -/
theorem integral_jointLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ)
    (hX : ∀ j, Measurable (X j))
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂jointLaw μ X) = ∫ ω, f (jointVector X ω) ∂μ := by
  exact integral_map_of_stronglyMeasurable
    (measurable_jointVector X hX) hf.stronglyMeasurable

/-- The signed real factorization defect is unchanged by joint-law transport. -/
theorem signedDefect_jointLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) :
    signedDefect (jointLaw μ X) (fun j x => x j) = signedDefect μ X := by
  have hp : Measurable (fun x : Fin d → ℝ => ∏ j : Fin d, x j) :=
    Finset.univ.measurable_prod (fun j _ => measurable_pi_apply j)
  have hJoint :
      (∫ x, ∏ j : Fin d, x j ∂jointLaw μ X) =
        ∫ ω, ∏ j : Fin d, X j ω ∂μ := by
    simpa only [jointVector] using
      integral_jointLaw μ X hX (fun x => ∏ j : Fin d, x j) hp
  have hMarginal (j : Fin d) :
      (∫ x, x j ∂jointLaw μ X) = ∫ ω, X j ω ∂μ := by
    simpa only [jointVector] using
      integral_jointLaw μ X hX (fun x => x j) (measurable_pi_apply j)
  simp only [signedDefect, hJoint, hMarginal]

theorem defect_jointLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) :
    defect (jointLaw μ X) (fun j x => x j) = defect μ X := by
  unfold defect
  rw [signedDefect_jointLaw μ X hX]

/-- Almost sure coordinate bounds on any source space give an admissible
probability law on the common real cube. -/
theorem jointLaw_admissible {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin d → Ω → ℝ)
    (hX : ∀ j, Measurable (X j))
    (hB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) :
    AdmissibleLaw d (jointLaw μ X) := by
  refine ⟨jointLaw_probability μ X, ae_all_iff.mpr ?_⟩
  intro j
  change ∀ᵐ x ∂μ.map (jointVector X), |x j| ≤ 1
  rw [ae_map_iff (measurable_jointVector X hX).aemeasurable
    (measurableSet_le (measurable_pi_apply j).abs measurable_const)]
  exact hB j

/-- Every eligible family contributes its exact defect to the literal set
whose supremum is defined in the source interface. -/
theorem defect_mem_lawValues {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin d → Ω → ℝ)
    (hX : ∀ j, Measurable (X j))
    (hB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) :
    defect μ X ∈ lawValues d := by
  exact ⟨jointLaw μ X, jointLaw_admissible μ X hX hB,
    (defect_jointLaw μ X hX).symm⟩

theorem admissible_defect_le_constant {d : ℕ} (hd : 2 ≤ d)
    (μ : Measure (Fin d → ℝ)) (hμ : AdmissibleLaw d μ) :
    defect μ (fun j x => x j) ≤ constant d := by
  letI : IsProbabilityMeasure μ := hμ.1
  exact defect_le_constant μ hd (fun j x => x j)
    (fun j => measurable_pi_apply j)
    (fun j => hμ.2.mono (fun x hx => hx j))

theorem mem_lawValues_le_constant {d : ℕ} (hd : 2 ≤ d) {v : ℝ}
    (hv : v ∈ lawValues d) : v ≤ constant d := by
  rcases hv with ⟨μ, hμ, rfl⟩
  exact admissible_defect_le_constant hd μ hμ

theorem lawValues_bddAbove {d : ℕ} (hd : 2 ≤ d) :
    BddAbove (lawValues d) :=
  ⟨constant d, fun _ hv => mem_lawValues_le_constant hd hv⟩

/-- The pushforward of the uniform single-negative-coordinate construction. -/
noncomputable def witnessLaw (d : ℕ) (hd : 0 < d) :
    Measure (Fin d → ℝ) :=
  jointLaw (witnessMeasure d hd) singleNegative

theorem witnessLaw_admissible {d : ℕ} (hd : 0 < d) :
    AdmissibleLaw d (witnessLaw d hd) := by
  letI : IsProbabilityMeasure (witnessMeasure d hd) :=
    witnessMeasure_probability d hd
  exact jointLaw_admissible (witnessMeasure d hd) singleNegative
    (fun j => singleNegative_measurable j)
    (fun j => ae_of_all _ (fun k => (singleNegative_abs j k).le))

theorem witnessLaw_defect {d : ℕ} (hd : 2 ≤ d) :
    defect (witnessLaw d (by omega)) (fun j x => x j) = constant d := by
  unfold witnessLaw
  rw [defect_jointLaw _ _ (fun j => singleNegative_measurable j)]
  exact witness_defect hd

theorem constant_mem_lawValues {d : ℕ} (hd : 2 ≤ d) :
    constant d ∈ lawValues d := by
  exact ⟨witnessLaw d (by omega), witnessLaw_admissible (by omega),
    (witnessLaw_defect hd).symm⟩

theorem lawValues_nonempty {d : ℕ} (hd : 2 ≤ d) :
    (lawValues d).Nonempty :=
  ⟨constant d, constant_mem_lawValues hd⟩

/-- The sharp constant is the actual supremum over all admissible joint laws. -/
theorem supremum_eq_constant {d : ℕ} (hd : 2 ≤ d) :
    supremum d = constant d := by
  unfold supremum
  apply le_antisymm
  · exact csSup_le (lawValues_nonempty hd)
      (fun _ hv => mem_lawValues_le_constant hd hv)
  · exact le_csSup (lawValues_bddAbove hd) (constant_mem_lawValues hd)

theorem defect_le_supremum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ) (hX : ∀ j, Measurable (X j))
    (hB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ 1) :
    defect μ X ≤ supremum d := by
  exact le_csSup (lawValues_bddAbove hd) (defect_mem_lawValues μ X hX hB)

end CF.P01.RealInterval

#print axioms CF.P01.RealInterval.defect_jointLaw
#print axioms CF.P01.RealInterval.witnessLaw_defect
#print axioms CF.P01.RealInterval.supremum_eq_constant
