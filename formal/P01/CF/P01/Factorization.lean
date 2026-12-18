import Mathlib

/-!
# P01 pilot R31 — the complex factorization defect

Source: CF v11 `PAPERS/P01_CFPROFILE/main.tex`, especially lines 71–112.
Source SHA256: abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.

This file establishes the first normalization step for the prescribed-mean
problem: multiplying individual coordinates by deterministic complex phases
rotates the factorization defect by their product, so its modulus is unchanged.

It does NOT claim the sharp prescribed-mean profile theorem, the existence
of saturated couplings, or any classification of equality cases.
-/

namespace CF.P01

open MeasureTheory

/-- Complex factorization defect for a finite family of random variables.
    When applied to measurable unit-disk variables on a probability space,
    every integral is well-defined and finite. -/
noncomputable def factorizationDefect
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Z : Fin d → Ω → ℂ) : ℂ :=
  (∫ ω, ∏ j : Fin d, Z j ω ∂μ) -
    ∏ j : Fin d, (∫ ω, Z j ω ∂μ)

/-- Deterministic scalar phases factor out of a finite product. -/
theorem rotated_product
    {Ω : Type*} {d : ℕ}
    (a : Fin d → ℂ) (Z : Fin d → Ω → ℂ) (ω : Ω) :
    (∏ j : Fin d, a j * Z j ω) =
      (∏ j : Fin d, a j) * (∏ j : Fin d, Z j ω) := by
  rw [← Finset.prod_mul_distrib]

/-- The factorization defect is covariant under deterministic phase
    rotations, without imposing independence of the coordinates. -/
theorem factorizationDefect_rotate
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (a : Fin d → ℂ) (Z : Fin d → Ω → ℂ) :
    factorizationDefect μ (fun j ω => a j * Z j ω) =
      (∏ j : Fin d, a j) * factorizationDefect μ Z := by
  have hJoint :
      (∫ ω, (∏ j : Fin d, a j * Z j ω) ∂μ) =
        (∏ j : Fin d, a j) *
          (∫ ω, (∏ j : Fin d, Z j ω) ∂μ) := by
    simp_rw [rotated_product a Z]
    rw [integral_const_mul]
  have hMarginal :
      (∏ j : Fin d, (∫ ω, a j * Z j ω ∂μ)) =
        (∏ j : Fin d, a j) *
          (∏ j : Fin d, (∫ ω, Z j ω ∂μ)) := by
    simp_rw [integral_const_mul]
    rw [Finset.prod_mul_distrib]
  unfold factorizationDefect
  rw [hJoint, hMarginal]
  ring

/-- Unit-modulus rotations leave the modulus of the defect invariant,
    which justifies the source's normalization of the mean phases. -/
theorem factorizationDefect_rotate_norm
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (a : Fin d → ℂ) (Z : Fin d → Ω → ℂ)
    (ha : ∀ j, ‖a j‖ = 1) :
    ‖factorizationDefect μ (fun j ω => a j * Z j ω)‖ =
      ‖factorizationDefect μ Z‖ := by
  rw [factorizationDefect_rotate, norm_mul]
  have hprod : ‖∏ j : Fin d, a j‖ = 1 := by
    rw [norm_prod]
    simp [ha]
  rw [hprod, one_mul]

end CF.P01

#print axioms CF.P01.rotated_product
#print axioms CF.P01.factorizationDefect_rotate
#print axioms CF.P01.factorizationDefect_rotate_norm
