import CF.P01.Factorization

/-!
# P01 R32 — algebraic common-sign coupling

The source P01 thm:profile, lines 119–122 and 153–154, uses a single
fair sign for every coordinate in the unsaturated regime.

Here we formalize the exact finite two-point averaging identities before
connecting them to the actual probability measure and trigonometric
parameterization. These formulas are analytic/algebraic, not an exhaustive
finite-state certificate and not yet the complete attainment theorem.
-/

namespace CF.P01

/-- A two-state common-sign family built from a complex phase vector.
    The same Boolean state is shared by every coordinate. -/
def fairSigned {d : ℕ} (a : Fin d → ℂ) (ε : Bool) (j : Fin d) : ℂ :=
  if ε then a j else star (a j)

/-- Average on two equally weighted states. -/
noncomputable def fairAverage (f : Bool → ℂ) : ℂ :=
  (f true + f false) / 2

/-- One coordinate has the prescribed arithmetic symmetric mean. -/
theorem fairSigned_marginal {d : ℕ} (a : Fin d → ℂ) (j : Fin d) :
    fairAverage (fun ε => fairSigned a ε j) =
      (a j + star (a j)) / 2 := by
  rfl

/-- A single fair sign forces the product to have exactly two values. -/
theorem fairSigned_product {d : ℕ} (a : Fin d → ℂ) (ε : Bool) :
    (∏ j : Fin d, fairSigned a ε j) =
      if ε then (∏ j : Fin d, a j)
      else (∏ j : Fin d, star (a j)) := by
  cases ε <;> simp [fairSigned]

/-- The exact joint product average of the common-sign construction. -/
theorem fairSigned_joint_mean {d : ℕ} (a : Fin d → ℂ) :
    fairAverage (fun ε => ∏ j : Fin d, fairSigned a ε j) =
      ((∏ j : Fin d, a j) + (∏ j : Fin d, star (a j))) / 2 := by
  simp [fairAverage, fairSigned]

/-- The two-state complex factorization defect, before passing to a
    probability integral. -/
noncomputable def fairSignedDefect {d : ℕ} (a : Fin d → ℂ) : ℂ :=
  fairAverage (fun ε => ∏ j : Fin d, fairSigned a ε j) -
    ∏ j : Fin d, fairAverage (fun ε => fairSigned a ε j)

/-- An explicit product/mean expression for the common-sign defect. -/
theorem fairSignedDefect_formula {d : ℕ} (a : Fin d → ℂ) :
    fairSignedDefect a =
      ((∏ j : Fin d, a j) + (∏ j : Fin d, star (a j))) / 2 -
        ∏ j : Fin d, ((a j + star (a j)) / 2) := by
  simp [fairSignedDefect, fairSigned_joint_mean, fairSigned_marginal]

/-- At unit phases, both signs give unit-modulus coordinates.
    There is no independence assumption: every coordinate shares ε. -/
theorem fairSigned_norm_one {d : ℕ}
    (a : Fin d → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (ε : Bool) (j : Fin d) :
    ‖fairSigned a ε j‖ = 1 := by
  cases ε <;> simp [fairSigned, norm_star, ha j]

/-- In dimension two, the common-sign defect is exactly the product
    of the centered phase differences. -/
theorem fair_covariance_factorization (a b : ℂ) :
    ((a * b + star (a * b)) / 2) -
      ((a + star a) / 2) * ((b + star b) / 2) =
        ((a - star a) / 2) * ((b - star b) / 2) := by
  rw [star_mul]
  ring

end CF.P01

#print axioms CF.P01.fairSigned_marginal
#print axioms CF.P01.fairSigned_product
#print axioms CF.P01.fairSigned_joint_mean
#print axioms CF.P01.fairSignedDefect_formula
#print axioms CF.P01.fairSigned_norm_one
#print axioms CF.P01.fair_covariance_factorization
