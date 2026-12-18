import CF.P01.Factorization

/-!
# P01 A16: the literal real unit-interval problem

The source constant, absolute real factorization defect and supremum over
actual joint probability laws are kept separate from the complex Fourier
problem. The universal probability theorem will retain arbitrary source spaces.
-/

open MeasureTheory Set

namespace CF.P01.RealInterval

noncomputable def signedDefect {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) : ℝ :=
  (∫ ω, ∏ j : Fin d, X j ω ∂μ) -
    ∏ j : Fin d, (∫ ω, X j ω ∂μ)

noncomputable def defect {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : Fin d → Ω → ℝ) : ℝ :=
  |signedDefect μ X|

noncomputable def constant (d : ℕ) : ℝ :=
  1 + (1 - 2 / (d : ℝ)) ^ d

def AdmissibleLaw (d : ℕ) (μ : Measure (Fin d → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ x ∂μ, ∀ j : Fin d, |x j| ≤ 1

noncomputable def lawValues (d : ℕ) : Set ℝ :=
  {v | ∃ μ : Measure (Fin d → ℝ), AdmissibleLaw d μ ∧
    v = defect μ (fun j x => x j)}

noncomputable def supremum (d : ℕ) : ℝ :=
  sSup (lawValues d)

end CF.P01.RealInterval
