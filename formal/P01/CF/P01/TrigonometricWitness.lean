import CF.P01.CommonSign

/-!
# P01 R33: common-sign trigonometric coupling

For any real angles theta_j, a single fair sign yields unit complex
coordinates with marginal averages cos(theta_j) and joint product
average cos(sum theta_j). This is an exact analytic two-atom witness,
not a numerical or finite-search certificate.

The bridge from fairAverage to a probability integral is a separate
Lean obligation, as are nonnegativity of the deficit and sharp upper
bounds. No full attainment theorem is asserted here.
-/

namespace CF.P01

noncomputable def angularPhase (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

theorem angularPhase_average (θ : ℝ) :
    (angularPhase θ + angularPhase (-θ)) / 2 = (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos]
  change
    (Complex.exp ((θ : ℂ) * Complex.I) +
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) / 2 =
      (Complex.exp ((θ : ℂ) * Complex.I) +
        Complex.exp (-(θ : ℂ) * Complex.I)) / 2
  simp

theorem angularPhase_prod {d : ℕ} (θ : Fin d → ℝ) :
    (∏ j : Fin d, angularPhase (θ j)) =
      angularPhase (∑ j : Fin d, θ j) := by
  unfold angularPhase
  rw [← Complex.exp_sum]
  congr 1
  simp only [← Finset.sum_mul]
  norm_cast

noncomputable def angularCommonSign {d : ℕ}
    (θ : Fin d → ℝ) (ε : Bool) (j : Fin d) : ℂ :=
  if ε then angularPhase (θ j) else angularPhase (-θ j)

theorem angularCommonSign_norm_one {d : ℕ}
    (θ : Fin d → ℝ) (ε : Bool) (j : Fin d) :
    ‖angularCommonSign θ ε j‖ = 1 := by
  have hphase (u : ℝ) : ‖angularPhase u‖ = 1 := by
    simp [angularPhase, Complex.norm_exp]
  cases ε <;> simpa [angularCommonSign] using hphase _

theorem angularCommonSign_marginal {d : ℕ}
    (θ : Fin d → ℝ) (j : Fin d) :
    fairAverage (fun ε => angularCommonSign θ ε j) =
      (Real.cos (θ j) : ℂ) := by
  change (angularPhase (θ j) + angularPhase (-(θ j))) / 2 = _
  exact angularPhase_average (θ j)

theorem angularCommonSign_joint {d : ℕ}
    (θ : Fin d → ℝ) :
    fairAverage (fun ε => ∏ j : Fin d, angularCommonSign θ ε j) =
      (Real.cos (∑ j : Fin d, θ j) : ℂ) := by
  have hneg : (∏ j : Fin d, angularPhase (-θ j)) =
      angularPhase (-(∑ j : Fin d, θ j)) := by
    simpa only [Finset.sum_neg_distrib] using
      (angularPhase_prod (fun j : Fin d => -θ j))
  change ((∏ j : Fin d, angularPhase (θ j)) +
    (∏ j : Fin d, angularPhase (-θ j))) / 2 = _
  rw [angularPhase_prod θ, hneg]
  exact angularPhase_average (∑ j : Fin d, θ j)

theorem angularCommonSign_defect {d : ℕ} (θ : Fin d → ℝ) :
    fairAverage (fun ε => ∏ j : Fin d, angularCommonSign θ ε j) -
      ∏ j : Fin d, fairAverage (fun ε => angularCommonSign θ ε j) =
      (Real.cos (∑ j : Fin d, θ j) : ℂ) -
        ∏ j : Fin d, (Real.cos (θ j) : ℂ) := by
  rw [angularCommonSign_joint]
  simp_rw [angularCommonSign_marginal]

theorem two_angle_cosine_deficit (θ φ : ℝ) :
    Real.cos θ * Real.cos φ - Real.cos (θ + φ) =
      Real.sin θ * Real.sin φ := by
  rw [Real.cos_add]
  ring

end CF.P01

#print axioms CF.P01.angularPhase_average
#print axioms CF.P01.angularPhase_prod
#print axioms CF.P01.angularCommonSign_norm_one
#print axioms CF.P01.angularCommonSign_marginal
#print axioms CF.P01.angularCommonSign_joint
#print axioms CF.P01.angularCommonSign_defect
#print axioms CF.P01.two_angle_cosine_deficit
