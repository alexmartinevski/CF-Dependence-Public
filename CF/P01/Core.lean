module

public import Mathlib

@[expose] public section

-- Source: CF/P01/Factorization.lean
section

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

end

-- Source: CF/P01/CommonSign.lean
section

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

end

-- Source: CF/P01/CenteredCovariance.lean
section

/-!
# P01 R32: centered complex covariance identity

P01, proof of thm:profile, lines 130–149, starts by splitting the
factorization defect into a centered covariance and a lower-dimensional
remainder. This module proves the exact two-variable algebraic
probability identity on arbitrary probability spaces.

This is NOT yet the complex Cauchy–Schwarz upper bound or the sharp
prescribed-mean profile.
-/

namespace CF.P01

open MeasureTheory

/-- The two-coordinate factorization defect as an ordinary complex
    probability integral. No independence assumption is present. -/
noncomputable def pairDefect
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z W : Ω → ℂ) : ℂ :=
  (∫ ω, Z ω * W ω ∂μ) -
    (∫ ω, Z ω ∂μ) * (∫ ω, W ω ∂μ)

/-- Expanding two centered variables and integrating gives the
    product mean identity. Integrability is stated explicitly. -/
theorem integral_centered_product
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ)
    (hZ : Integrable Z μ) (hW : Integrable W μ)
    (hZW : Integrable (fun ω => Z ω * W ω) μ) :
    (∫ ω, (Z ω - (∫ u, Z u ∂μ)) *
      (W ω - (∫ u, W u ∂μ)) ∂μ) =
      (∫ ω, Z ω * W ω ∂μ) -
        (∫ ω, Z ω ∂μ) * (∫ ω, W ω ∂μ) := by
  let m : ℂ := ∫ ω, Z ω ∂μ
  let n : ℂ := ∫ ω, W ω ∂μ
  have hmW : Integrable (fun ω => m * W ω) μ := hW.const_mul m
  have hnZ : Integrable (fun ω => n * Z ω) μ := hZ.const_mul n
  calc
    (∫ ω, (Z ω - (∫ u, Z u ∂μ)) *
        (W ω - (∫ u, W u ∂μ)) ∂μ) =
      (∫ ω, Z ω * W ω - m * W ω - n * Z ω + m * n ∂μ) := by
        congr 1
        funext ω
        dsimp [m, n]
        ring
    _ = (∫ ω, Z ω * W ω ∂μ) - m * n := by
      have hAdd := integral_add ((hZW.sub hmW).sub hnZ)
        (integrable_const (m * n))
      have hSub := integral_sub (hZW.sub hmW) hnZ
      have hSub2 := integral_sub hZW hmW
      simp only [Pi.sub_apply, Pi.add_apply, integral_const] at hAdd hSub hSub2
      rw [hAdd, hSub, hSub2, integral_const_mul, integral_const_mul]
      have hMass : μ.real Set.univ = 1 := by simp
      rw [hMass]
      simp [m, n] <;> ring
    _ = (∫ ω, Z ω * W ω ∂μ) -
        (∫ ω, Z ω ∂μ) * (∫ ω, W ω ∂μ) := rfl

/-- The centered expectation is exactly the complex defect. -/
theorem pairDefect_eq_centered
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ)
    (hZ : Integrable Z μ) (hW : Integrable W μ)
    (hZW : Integrable (fun ω => Z ω * W ω) μ) :
    pairDefect μ Z W =
      ∫ ω, (Z ω - (∫ u, Z u ∂μ)) *
        (W ω - (∫ u, W u ∂μ)) ∂μ := by
  exact (integral_centered_product μ Z W hZ hW hZW).symm

end CF.P01

end

-- Source: CF/P01/InductionSplit.lean
section

/-!
# P01 R34: exact induction split and complex triangle inequality

The P01 upper-bound induction (the step preceding equation eq:step)
splits the last coordinate into a centered covariance term and the
previous defect. This is the algebraic and norm-theoretic part of the
induction. Cauchy-Schwarz and angular optimization remain separate.
-/

namespace CF.P01

open MeasureTheory

theorem defect_split_algebra (joint u previous r : ℂ) :
    joint - previous * r =
      (joint - u * r) + r * (u - previous) := by
  ring

theorem defect_split_norm
    (joint u previous : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ‖joint - previous * (r : ℂ)‖ ≤
      ‖joint - u * (r : ℂ)‖ + r * ‖u - previous‖ := by
  rw [defect_split_algebra]
  calc
    ‖(joint - u * (r : ℂ)) + (r : ℂ) * (u - previous)‖ ≤
        ‖joint - u * (r : ℂ)‖ + ‖(r : ℂ) * (u - previous)‖ :=
      norm_add_le _ _
    _ = ‖joint - u * (r : ℂ)‖ + r * ‖u - previous‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem last_coordinate_defect_split
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W Z : Ω → ℂ)
    (previous : ℂ) (r : ℝ)
    (hmean : (∫ ω, Z ω ∂μ) = (r : ℂ)) :
    (∫ ω, W ω * Z ω ∂μ) - previous * (r : ℂ) =
      pairDefect μ W Z + (r : ℂ) * ((∫ ω, W ω ∂μ) - previous) := by
  unfold pairDefect
  rw [hmean]
  ring

theorem last_coordinate_defect_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W Z : Ω → ℂ)
    (previous : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hmean : (∫ ω, Z ω ∂μ) = (r : ℂ)) :
    ‖(∫ ω, W ω * Z ω ∂μ) - previous * (r : ℂ)‖ ≤
      ‖pairDefect μ W Z‖ + r * ‖(∫ ω, W ω ∂μ) - previous‖ := by
  have h := defect_split_norm
    (∫ ω, W ω * Z ω ∂μ)
    (∫ ω, W ω ∂μ) previous r hr
  simpa only [pairDefect, hmean] using h

end CF.P01

end

-- Source: CF/P01/AngleInductionCore.lean
section

/-!
# P01 R47: exact scalar angle step in the non-saturated induction

Source: P01 thm:profile, lines 140–150, the passage from
t <= R' - cos S' to a new angle phi=arccos(R'-t).
This is a purely analytic trigonometric step. There is no
finite-state search or approximate trigonometric evaluation.
-/

namespace CF.P01

/-- The induction budget bounds the newly introduced angle. -/
theorem profile_arccos_le_previous_angle
    (R t S : ℝ) (hS0 : 0 ≤ S) (hSπ : S ≤ Real.pi)
    (ht : t ≤ R - Real.cos S) :
    Real.arccos (R - t) ≤ S := by
  have hCos : Real.cos S ≤ R - t := by linarith
  calc
    Real.arccos (R - t) ≤ Real.arccos (Real.cos S) :=
      Real.arccos_le_arccos hCos
    _ = S := Real.arccos_cos hS0 hSπ

/-- The exact cosine addition identity in the induction step. -/
theorem profile_angle_addition_identity
    (R t θ φ : ℝ) (hφ : R - t = Real.cos φ) :
    Real.sin θ * Real.sin φ + Real.cos θ * t =
      R * Real.cos θ - Real.cos (θ + φ) := by
  have ht : t = R - Real.cos φ := by linarith
  rw [ht, Real.cos_add]
  ring

/-- Moving from phi to the larger total angle loses no sharpness
    while all angles remain in [0,pi]. -/
theorem profile_angle_final_comparison
    (R t θ φ total : ℝ)
    (hθ : 0 ≤ θ) (hφ : 0 ≤ φ)
    (htotal : total ≤ Real.pi) (hθφ : θ + φ ≤ total)
    (hcos : R - t = Real.cos φ) :
    Real.sin θ * Real.sin φ + Real.cos θ * t ≤
      R * Real.cos θ - Real.cos total := by
  rw [profile_angle_addition_identity R t θ φ hcos]
  have hCos : Real.cos total ≤ Real.cos (θ + φ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) htotal hθφ
  linarith

/-- Closed scalar upper bound from the P01 induction hypothesis.
    Assumptions express 0<=theta, 0<=S, theta+S<=pi,
    nonnegative t and the prior-dimensional defect budget. -/
theorem profile_unsaturated_scalar_step
    (R t θ S : ℝ) (hR : R ≤ 1) (ht0 : 0 ≤ t)
    (hθ0 : 0 ≤ θ) (hS0 : 0 ≤ S)
    (htotal : θ + S ≤ Real.pi)
    (hbudget : t ≤ R - Real.cos S) :
    Real.sin θ * Real.sqrt (1 - (R - t) ^ 2) +
        Real.cos θ * t ≤
      R * Real.cos θ - Real.cos (θ + S) := by
  have hSπ : S ≤ Real.pi := by linarith
  let φ : ℝ := Real.arccos (R - t)
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hφle : φ ≤ S :=
    profile_arccos_le_previous_angle R t S hS0 hSπ hbudget
  have hCosLower : -1 ≤ Real.cos S := Real.neg_one_le_cos S
  have hxlo : -1 ≤ R - t := by linarith
  have hxhi : R - t ≤ 1 := by linarith
  have hcos : R - t = Real.cos φ :=
    (Real.cos_arccos hxlo hxhi).symm
  have hθφ : θ + φ ≤ θ + S := by linarith
  have hFinal := profile_angle_final_comparison R t θ φ
    (θ + S) hθ0 hφ0 htotal hθφ hcos
  simpa only [φ, Real.sin_arccos] using hFinal

end CF.P01

end

-- Source: CF/P01/AngleComplexBridge.lean
section

/-!
# P01 R48: reverse triangle and the complex-to-scalar induction bridge

The source P01 profile proof uses t=|u-R'| and the reverse
triangle inequality to show |R'-t| <= |u|. This module proves
that inequality, then combines its square-root consequence with
the exact non-saturated angular lemma from R47.
This is analytic and does not impose independence.
-/

namespace CF.P01

/-- Sharp reverse triangle inequality adapted to a nonnegative
    real reference mean R and its complex perturbation u. -/
theorem profile_reverse_triangle_reference
    (u : ℂ) (R t : ℝ) (hR : 0 ≤ R)
    (ht : t = ‖u - (R : ℂ)‖) :
    |R - t| ≤ ‖u‖ := by
  have hnR : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  have hlt : t ≤ ‖u‖ + R := by
    calc
      t = ‖u - (R : ℂ)‖ := ht
      _ ≤ ‖u‖ + ‖(R : ℂ)‖ := norm_sub_le _ _
      _ = ‖u‖ + R := by rw [hnR]
  have hrt : R ≤ t + ‖u‖ := by
    calc
      R = ‖(R : ℂ)‖ := hnR.symm
      _ = ‖((R : ℂ) - u) + u‖ := by simp
      _ ≤ ‖(R : ℂ) - u‖ + ‖u‖ := norm_add_le _ _
      _ = t + ‖u‖ := by
        rw [norm_sub_rev, ← ht]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Source P01 lines 140–149: the square-root covariance budget
    is dominated by the sharp final angular bound.
    This theorem is the complex-valued analytic induction hinge.
    The prior-dimensional induction estimate is precisely hbudget. -/
theorem profile_unsaturated_complex_angle_step
    (u : ℂ) (R t θ S : ℝ)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (ht0 : 0 ≤ t) (hθ0 : 0 ≤ θ) (hS0 : 0 ≤ S)
    (htotal : θ + S ≤ Real.pi)
    (hbudget : t ≤ R - Real.cos S)
    (ht : t = ‖u - (R : ℂ)‖) :
    Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
        Real.cos θ * t ≤
      R * Real.cos θ - Real.cos (θ + S) := by
  have hAbs : |R - t| ≤ ‖u‖ :=
    profile_reverse_triangle_reference u R t hR0 ht
  have hSquare : (R - t) ^ 2 ≤ ‖u‖ ^ 2 := by
    rcases le_total 0 (R - t) with hpos | hneg
    · have hle : R - t ≤ ‖u‖ := by
        simpa only [abs_of_nonneg hpos] using hAbs
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (add_nonneg (norm_nonneg u) hpos)]
    · have hle : -(R - t) ≤ ‖u‖ := by
        simpa only [abs_of_nonpos hneg] using hAbs
      have hn : 0 ≤ -(R - t) := neg_nonneg.mpr hneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hle)
        (add_nonneg (norm_nonneg u) hn)]
  have hRoot : Real.sqrt (1 - ‖u‖ ^ 2) ≤
      Real.sqrt (1 - (R - t) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [hSquare])
  have hθπ : θ ≤ Real.pi := by linarith
  have hSin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hNum := profile_unsaturated_scalar_step
    R t θ S hR1 ht0 hθ0 hS0 htotal hbudget
  calc
    Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
        Real.cos θ * t ≤
      Real.sin θ * Real.sqrt (1 - (R - t) ^ 2) +
        Real.cos θ * t :=
      by
        have hMul : Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) ≤
            Real.sin θ * Real.sqrt (1 - (R - t) ^ 2) :=
          mul_le_mul_of_nonneg_left hRoot hSin
        linarith only [hMul]
    _ ≤ R * Real.cos θ - Real.cos (θ + S) := hNum

end CF.P01

end

-- Source: CF/P01/CauchySchwarzBoundary.lean
section

/-!
# FORM P01 R36: sharp two-variable upper-bound ingredients

This module formalizes the universal unit-disk mean bound and the
Cauchy–Schwarz squared estimate in an arbitrary complex Hilbert space.
The latter will apply to the centered random variables after they
have been embedded in L². The L² identification and variance identity
remain explicit separate obligations.

No independence of random variables, finite-support enumeration,
numerical search, or new axioms enter this stage.
-/

namespace CF.P01

open MeasureTheory

/-- The expectation of a unit-disk-valued integrable random variable
    also lies in the unit disk. -/
theorem complex_mean_norm_le_one
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Integrable Z μ)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    ‖∫ ω, Z ω ∂μ‖ ≤ 1 := by
  calc
    ‖∫ ω, Z ω ∂μ‖ ≤ ∫ ω, ‖Z ω‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ (∫ _ω, (1 : ℝ) ∂μ) :=
      integral_mono_ae hZ.norm (integrable_const (1 : ℝ)) hBound
    _ = 1 := by simp

/-- Cauchy–Schwarz bounds the square of a complex covariance
    once its centered L² norms have the source variance bounds.
    This statement deliberately works in any complex Hilbert space. -/
theorem complex_cauchy_schwarz_squared
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (r s : ℝ)
    (hx : ‖x‖ ^ 2 ≤ 1 - r ^ 2)
    (hy : ‖y‖ ^ 2 ≤ 1 - s ^ 2) :
    ‖inner ℂ x y‖ ^ 2 ≤ (1 - r ^ 2) * (1 - s ^ 2) := by
  have hcs : ‖inner ℂ x y‖ ≤ ‖x‖ * ‖y‖ :=
    norm_inner_le_norm x y
  have hp : 0 ≤ ‖x‖ * ‖y‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsquare : ‖inner ℂ x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    have hn : 0 ≤ ‖inner ℂ x y‖ := norm_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hcs) (add_nonneg hp hn)]
  have ha : 0 ≤ 1 - r ^ 2 := (sq_nonneg (‖x‖)).trans hx
  have hprod : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤
      (1 - r ^ 2) * (1 - s ^ 2) :=
    mul_le_mul hx hy (sq_nonneg _) ha
  nlinarith [hsquare, hprod]

/-- The factorization defect for a single coordinate vanishes
    identically, without any integrability or probability assumptions. -/
theorem factorizationDefect_dim_one
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Fin 1 → Ω → ℂ) :
    factorizationDefect μ Z = 0 := by
  simp [factorizationDefect, Fin.prod_univ_succ]

end CF.P01

end

-- Source: CF/P01/L2Entry.lean
section

/-!
# P01 R38: bounded complex random variables in L²

Transport measurable unit-disk variables, and their centered versions,
into complex L². This removes the integrability side-condition from
the centered covariance theorem in the source setup.
The exact variance identity and L² inner-product identification remain
explicit separate obligations.
-/

namespace CF.P01

open MeasureTheory

/-- A measurable unit-disk variable is square-integrable. -/
theorem unitDisk_memLp_two
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    MemLp Z 2 μ :=
  MemLp.of_bound hZ.aestronglyMeasurable 1 hBound

/-- Its ordinary complex expectation exists without an additional integrability hypothesis. -/
theorem unitDisk_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    Integrable Z μ :=
  Integrable.of_bound hZ.aestronglyMeasurable 1 hBound

/-- The centered variable is also in complex L². -/
theorem centered_memLp_two
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    MemLp (fun ω => Z ω - ∫ u, Z u ∂μ) 2 μ := by
  have hInt := unitDisk_integrable μ Z hZ hBound
  have hMean : ‖∫ u, Z u ∂μ‖ ≤ 1 :=
    complex_mean_norm_le_one μ Z hInt hBound
  have hStrong : AEStronglyMeasurable
      (fun ω => Z ω - ∫ u, Z u ∂μ) μ := by fun_prop
  refine MemLp.of_bound hStrong 2 ?_
  filter_upwards [hBound] with ω hω
  calc
    ‖Z ω - ∫ u, Z u ∂μ‖ ≤ ‖Z ω‖ + ‖∫ u, Z u ∂μ‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add hω hMean
    _ = 2 := by norm_num

/-- The pointwise product of two unit-disk variables is integrable. -/
theorem unitDisk_integrable_product
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ) (hZ : Measurable Z) (hW : Measurable W)
    (hBoundZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (hBoundW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) :
    Integrable (fun ω => Z ω * W ω) μ := by
  have hStrong : AEStronglyMeasurable
      (fun ω => Z ω * W ω) μ := by fun_prop
  refine Integrable.of_bound hStrong 1 ?_
  filter_upwards [hBoundZ, hBoundW] with ω hz hw
  rw [norm_mul]
  calc
    ‖Z ω‖ * ‖W ω‖ ≤ 1 * 1 :=
      mul_le_mul hz hw (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

end CF.P01

end

-- Source: CF/P01/L2SharpCS.lean
section

/-!
# P01 R41: complex L² integral Cauchy–Schwarz

This is the infinite-probability-space analytic ingredient for P01:
the norm squared of an L² function is its squared-norm integral, and
the integral of g times the conjugate of f is controlled by the
product of these integrals.

The proof uses the genuine complex L² inner product and no
finite-state approximation or computational search.
-/

namespace CF.P01

open MeasureTheory

/-- The squared norm of the L² class of a square-integrable complex
    function is the Bochner integral of its pointwise norm square. -/
theorem complex_l2_norm_sq_as_integral
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  have hCoe : (hf.toLp f : Ω → ℂ) =ᵐ[μ] f :=
    hf.coeFn_toLp
  have hInner : inner ℂ (hf.toLp f) (hf.toLp f) =
      (∫ ω, ((‖f ω‖ ^ 2 : ℝ) : ℂ) ∂μ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hCoe] with ω hw
    rw [hw, RCLike.inner_apply, Complex.mul_conj']
    norm_cast
  have hEq : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) =
      ((∫ ω, ‖f ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    calc
      ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (hf.toLp f) (hf.toLp f) := by
            calc
              ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) =
                  (‖hf.toLp f‖ : ℂ) ^ 2 := by norm_cast
              _ = inner ℂ (hf.toLp f) (hf.toLp f) :=
                (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)).symm
      _ = (∫ ω, ((‖f ω‖ ^ 2 : ℝ) : ℂ) ∂μ) := hInner
      _ = ((∫ ω, ‖f ω‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_complex_ofReal
  exact Complex.ofReal_injective hEq

/-- Complex integral Cauchy–Schwarz, in its precise Bochner-integral
    form. Both functions may be arbitrarily dependent on the same
    underlying probability space (or more generally any measure space). -/
theorem complex_integral_cs_sq
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℂ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ ω, g ω * star (f ω) ∂μ‖ ^ 2 ≤
      (∫ ω, ‖f ω‖ ^ 2 ∂μ) *
      (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  let F : Ω →₂[μ] ℂ := hf.toLp f
  let G : Ω →₂[μ] ℂ := hg.toLp g
  have hF : (F : Ω → ℂ) =ᵐ[μ] f := hf.coeFn_toLp
  have hG : (G : Ω → ℂ) =ᵐ[μ] g := hg.coeFn_toLp
  have hInner : inner ℂ F G =
      (∫ ω, g ω * star (f ω) ∂μ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF, hG] with ω hfw hgw
    simp only [hfw, hgw, RCLike.inner_apply]
    rfl
  have hCS : ‖inner ℂ F G‖ ≤ ‖F‖ * ‖G‖ :=
    norm_inner_le_norm F G
  have hSq : ‖inner ℂ F G‖ ^ 2 ≤
      ‖F‖ ^ 2 * ‖G‖ ^ 2 := by
    have hh : 0 ≤ ‖inner ℂ F G‖ := norm_nonneg _
    have hprod : 0 ≤ ‖F‖ * ‖G‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖F‖ - ‖G‖)]
  have hFN : ‖F‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
    complex_l2_norm_sq_as_integral μ f hf
  have hGN : ‖G‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ :=
    complex_l2_norm_sq_as_integral μ g hg
  rw [← hInner, ← hFN, ← hGN]
  exact hSq

end CF.P01

end

-- Source: CF/P01/VarianceIdentity.lean
section

/-!
# P01 R42: exact complex variance identity on arbitrary probability spaces

A unit-disc-valued complex random variable satisfies
  E |Z - E Z|² = E |Z|² - |E Z|² ≤ 1 - |E Z|².
This is a purely analytical identity, not a two-atom computation.
-/

namespace CF.P01

open MeasureTheory

/-- The exact complex variance identity, with all integrability
    supplied by the unit-disk assumption. -/
theorem unitDisk_centered_variance_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    (∫ ω, ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2 ∂μ) =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖∫ u, Z u ∂μ‖ ^ 2 := by
  let m : ℂ := ∫ ω, Z ω ∂μ
  have hIntZ : Integrable Z μ := unitDisk_integrable μ Z hZ hBound
  have hL2 : MemLp Z 2 μ := unitDisk_memLp_two μ Z hZ hBound
  have hL2Center :
      MemLp (fun ω => Z ω - m) 2 μ :=
    centered_memLp_two μ Z hZ hBound
  have hIntSq : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    hL2.norm.integrable_sq
  have hIntSqCenter : Integrable (fun ω => ‖Z ω - m‖ ^ 2) μ :=
    hL2Center.norm.integrable_sq
  have hIntCross : Integrable (fun ω => inner ℂ m (Z ω)) μ := by
    simpa only [RCLike.inner_apply] using
      hIntZ.mul_const ((starRingEnd ℂ) m)
  have hCrossReal :
      (∫ ω, (inner ℂ (Z ω) m).re ∂μ) = ‖m‖ ^ 2 := by
    calc
      (∫ ω, (inner ℂ (Z ω) m).re ∂μ) =
          (∫ ω, (inner ℂ m (Z ω)).re ∂μ) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun ω => by
              simpa only [RCLike.re_eq_complex_re] using
                (inner_re_symm (𝕜 := ℂ) (Z ω) m))
      _ = (∫ ω, inner ℂ m (Z ω) ∂μ).re := by
        simpa only [RCLike.re_eq_complex_re] using
          (integral_re hIntCross)
      _ = (inner ℂ m m).re := by rw [integral_inner hIntZ m]
      _ = ‖m‖ ^ 2 := by
        simpa only [RCLike.re_eq_complex_re] using
          (norm_sq_eq_re_inner (𝕜 := ℂ) m).symm
  have hPoint (ω : Ω) :
      ‖Z ω - m‖ ^ 2 =
        ‖Z ω‖ ^ 2 - 2 * (inner ℂ (Z ω) m).re + ‖m‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) (Z ω) m
  have hIntCrossReal : Integrable
      (fun ω => (inner ℂ (Z ω) m).re) μ := by
    have hConj : Integrable (fun ω => inner ℂ (Z ω) m) μ := by
      have hMeas : AEStronglyMeasurable
          (fun ω => inner ℂ (Z ω) m) μ := by fun_prop
      refine Integrable.of_bound hMeas (‖m‖) ?_
      filter_upwards [hBound] with ω hw
      calc
        ‖inner ℂ (Z ω) m‖ ≤ ‖Z ω‖ * ‖m‖ :=
          norm_inner_le_norm _ _
        _ ≤ 1 * ‖m‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = ‖m‖ := one_mul _
    exact hConj.re
  have hDiff : Integrable
      (fun ω => ‖Z ω‖ ^ 2 -
        2 * (inner ℂ (Z ω) m).re) μ :=
    hIntSq.sub (hIntCrossReal.const_mul 2)
  have hIntegral :
      (∫ ω, ‖Z ω‖ ^ 2 -
        2 * (inner ℂ (Z ω) m).re + ‖m‖ ^ 2 ∂μ) =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) -
        2 * (∫ ω, (inner ℂ (Z ω) m).re ∂μ) + ‖m‖ ^ 2 := by
    have hAdd := integral_add hDiff (integrable_const (‖m‖ ^ 2))
    have hSub := integral_sub hIntSq (hIntCrossReal.const_mul 2)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const] at hAdd hSub
    rw [hAdd, hSub, integral_const_mul]
    have hMass : μ.real Set.univ = 1 := by simp
    rw [hMass]
    simp
  change (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) =
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2
  calc
    (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) =
        (∫ ω, ‖Z ω‖ ^ 2 -
          2 * (inner ℂ (Z ω) m).re + ‖m‖ ^ 2 ∂μ) := by
            exact integral_congr_ae (Filter.Eventually.of_forall hPoint)
    _ = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) -
      2 * (∫ ω, (inner ℂ (Z ω) m).re ∂μ) + ‖m‖ ^ 2 := hIntegral
    _ = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
      rw [hCrossReal]
      ring

/-- The centered complex second moment is at most 1-|E Z|². -/
theorem unitDisk_centered_variance_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z)
    (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) :
    (∫ ω, ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2 ∂μ) ≤
      1 - ‖∫ u, Z u ∂μ‖ ^ 2 := by
  have hMem : MemLp Z 2 μ := unitDisk_memLp_two μ Z hZ hBound
  have hSqInt : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    hMem.norm.integrable_sq
  have hSqBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 ≤ 1 := by
    filter_upwards [hBound] with ω hw
    nlinarith [mul_nonneg (norm_nonneg (Z ω)) (sub_nonneg.mpr hw)]
  have hSqIntegral :
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ (1 : ℝ) := by
    calc
      (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤
          (∫ _ω, (1 : ℝ) ∂μ) :=
            integral_mono_ae hSqInt (integrable_const 1) hSqBound
      _ = 1 := by simp
  rw [unitDisk_centered_variance_identity μ Z hZ hBound]
  linarith

end CF.P01

end

-- Source: CF/P01/CovarianceUpper.lean
section

/-!
# P01 R43: sharp complex covariance inequality for arbitrary dependence

For any measurable complex unit-disk-valued pair on a probability space,
  |E(ZW)-EZ EW|² ≤ (1-|EZ|²)(1-|EW|²).
This is the universal upper-bound core in the paper's dimension two
case. It uses the genuine complex L² Cauchy–Schwarz inequality.
-/

namespace CF.P01

open MeasureTheory

/-- Sharp squared covariance inequality for dependent complex
    variables with values in the closed unit disk. -/
theorem complex_unitDisk_covariance_sq_le
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ)
    (hZ : Measurable Z) (hW : Measurable W)
    (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) :
    ‖pairDefect μ Z W‖ ^ 2 ≤
      (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) *
      (1 - ‖∫ ω, W ω ∂μ‖ ^ 2) := by
  let m : ℂ := ∫ ω, Z ω ∂μ
  let n : ℂ := ∫ ω, W ω ∂μ
  have hIZ : Integrable Z μ := unitDisk_integrable μ Z hZ hBZ
  have hIW : Integrable W μ := unitDisk_integrable μ W hW hBW
  have hIZW : Integrable (fun ω => Z ω * W ω) μ :=
    unitDisk_integrable_product μ Z W hZ hW hBZ hBW
  have hMeanZ : ‖m‖ ≤ 1 := complex_mean_norm_le_one μ Z hIZ hBZ
  have hMeanW : ‖n‖ ≤ 1 := complex_mean_norm_le_one μ W hIW hBW
  have hCStar : MemLp (fun ω => star (Z ω - m)) 2 μ := by
    have hStrong : AEStronglyMeasurable
        (fun ω => star (Z ω - m)) μ := by fun_prop
    refine MemLp.of_bound hStrong 2 ?_
    filter_upwards [hBZ] with ω hz
    calc
      ‖star (Z ω - m)‖ = ‖Z ω - m‖ := norm_star _
      _ ≤ ‖Z ω‖ + ‖m‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hCW : MemLp (fun ω => W ω - n) 2 μ :=
    centered_memLp_two μ W hW hBW
  have hCS := complex_integral_cs_sq μ
    (fun ω => star (Z ω - m)) (fun ω => W ω - n) hCStar hCW
  have hProdPoint (ω : Ω) :
      (W ω - n) * star (star (Z ω - m)) =
        (Z ω - m) * (W ω - n) := by
    simp only [star_star]
    ring
  have hProdIntegral :
      (∫ ω, (W ω - n) * star (star (Z ω - m)) ∂μ) =
      (∫ ω, (Z ω - m) * (W ω - n) ∂μ) :=
    integral_congr_ae (Filter.Eventually.of_forall hProdPoint)
  rw [hProdIntegral] at hCS
  have hCS' :
      ‖∫ ω, (Z ω - m) * (W ω - n) ∂μ‖ ^ 2 ≤
        (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) *
        (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) := by
    simpa only [norm_star] using hCS
  have hVarZ :
      (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) ≤ 1 - ‖m‖ ^ 2 :=
    unitDisk_centered_variance_le μ Z hZ hBZ
  have hVarW :
      (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) ≤ 1 - ‖n‖ ^ 2 :=
    unitDisk_centered_variance_le μ W hW hBW
  have hNZ : 0 ≤ 1 - ‖m‖ ^ 2 := by
    nlinarith [norm_nonneg m]
  have hWN : 0 ≤
      (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hProd :
      (∫ ω, ‖Z ω - m‖ ^ 2 ∂μ) *
        (∫ ω, ‖W ω - n‖ ^ 2 ∂μ) ≤
        (1 - ‖m‖ ^ 2) * (1 - ‖n‖ ^ 2) :=
    mul_le_mul hVarZ hVarW hWN hNZ
  change ‖pairDefect μ Z W‖ ^ 2 ≤
      (1 - ‖m‖ ^ 2) * (1 - ‖n‖ ^ 2)
  rw [pairDefect_eq_centered μ Z W hIZ hIW hIZW]
  exact hCS'.trans hProd

end CF.P01

end

-- Source: CF/P01/ProbabilityInductionStep.lean
section

/-!
# P01 R49 — the full probabilistic one-step unsaturated upper bound

Combines the genuine complex L² covariance inequality (R43),
the exact expectation split (R34), and the angular bound (R48).
The two random variables here can have arbitrary joint dependence.

This proves the source's induction step for W = product of previous
coordinates and Z = last coordinate, once the previous induction
hypothesis t <= R - cos(S) and the last mean cos(theta) are supplied.
No finite-state assumption, approximation, or optimization certificate.
-/

namespace CF.P01

open MeasureTheory

/-- One probabilistic induction step of P01 thm:profile, in the
    non-saturated regime. There is no independence hypothesis. -/
theorem profile_unsaturated_probability_step
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W Z : Ω → ℂ)
    (hW : Measurable W) (hZ : Measurable Z)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1)
    (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (R θ S : ℝ)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hθ0 : 0 ≤ θ) (hS0 : 0 ≤ S)
    (hθcos : 0 ≤ Real.cos θ)
    (hθS : θ + S ≤ Real.pi)
    (hMeanZ : (∫ ω, Z ω ∂μ) = (Real.cos θ : ℂ))
    (hPrevious :
      ‖(∫ ω, W ω ∂μ) - (R : ℂ)‖ ≤ R - Real.cos S) :
    ‖(∫ ω, W ω * Z ω ∂μ) -
        ((R * Real.cos θ : ℝ) : ℂ)‖ ≤
      R * Real.cos θ - Real.cos (θ + S) := by
  let u : ℂ := ∫ ω, W ω ∂μ
  let t : ℝ := ‖u - (R : ℂ)‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have hT : t ≤ R - Real.cos S := by
    simpa [t, u] using hPrevious
  have hIW : Integrable W μ := unitDisk_integrable μ W hW hBW
  have hIZ : Integrable Z μ := unitDisk_integrable μ Z hZ hBZ
  have hUW : ‖u‖ ≤ 1 := complex_mean_norm_le_one μ W hIW hBW
  have hUZ : ‖∫ ω, Z ω ∂μ‖ ≤ 1 :=
    complex_mean_norm_le_one μ Z hIZ hBZ
  have hU0 : 0 ≤ (1 : ℝ) - ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg u]
  have hV0 : 0 ≤ (1 : ℝ) - ‖∫ ω, Z ω ∂μ‖ ^ 2 := by
    nlinarith [norm_nonneg (∫ ω, Z ω ∂μ)]
  have hCovSq := complex_unitDisk_covariance_sq_le
    μ W Z hW hZ hBW hBZ
  have hCovRoot :
      ‖pairDefect μ W Z‖ ≤
        Real.sqrt (1 - ‖u‖ ^ 2) *
          Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) := by
    have hRootSq :
        (Real.sqrt (1 - ‖u‖ ^ 2) *
          Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2)) ^ 2 =
            (1 - ‖u‖ ^ 2) * (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hU0, Real.sq_sqrt hV0]
    have hProd : 0 ≤
        Real.sqrt (1 - ‖u‖ ^ 2) *
          Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    change ‖pairDefect μ W Z‖ ^ 2 ≤
      (1 - ‖u‖ ^ 2) * (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) at hCovSq
    nlinarith [norm_nonneg (pairDefect μ W Z), hRootSq]
  have hθπ : θ ≤ Real.pi := by linarith
  have hSin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hVnorm : ‖∫ ω, Z ω ∂μ‖ = Real.cos θ := by
    rw [hMeanZ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθcos]
  have hSinRoot :
      Real.sqrt (1 - ‖∫ ω, Z ω ∂μ‖ ^ 2) = Real.sin θ := by
    rw [hVnorm]
    have hNonneg : 0 ≤ (1 : ℝ) - Real.cos θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    have hSqrtSq := Real.sq_sqrt hNonneg
    nlinarith [Real.sqrt_nonneg (1 - Real.cos θ ^ 2),
      Real.sin_sq_add_cos_sq θ]
  have hCov :
      ‖pairDefect μ W Z‖ ≤
        Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) := by
    rw [hSinRoot] at hCovRoot
    nlinarith [hCovRoot]
  have hSplit := last_coordinate_defect_bound
    μ W Z (R : ℂ) (Real.cos θ) hθcos hMeanZ
  have hAngle := profile_unsaturated_complex_angle_step
    u R t θ S hR0 hR1 ht0 hθ0 hS0 hθS hT rfl
  have hFinal :
      ‖(∫ ω, W ω * Z ω ∂μ) -
        (R : ℂ) * (Real.cos θ : ℂ)‖ ≤
        R * Real.cos θ - Real.cos (θ + S) := by
    calc
      ‖(∫ ω, W ω * Z ω ∂μ) -
        (R : ℂ) * (Real.cos θ : ℂ)‖ ≤
        ‖pairDefect μ W Z‖ + Real.cos θ * t := by
          simpa only [u, t] using hSplit
      _ ≤ Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
        Real.cos θ * t := by linarith only [hCov]
      _ ≤ R * Real.cos θ - Real.cos (θ + S) := hAngle
  simpa only [← Complex.ofReal_mul] using hFinal

end CF.P01

end

-- Source: CF/P01/FiniteProductBound.lean
section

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

end

-- Source: CF/P01/FiniteProfileUnsaturated.lean
section

/-!
# P01 R51 — exact non-saturated finite-dimensional upper bound

Induct on an arbitrary finite family of complex unit-disk random
variables. The angular mean constraints are
 E Z_i = cos(theta_i), theta_i >= 0, cos(theta_i) >= 0.
For total angle at most pi, the norm of the factorization defect
is bounded by product cos(theta_i) minus cos(sum theta_i).

At each step the previous product is measurable, integrable, and
unit-disk-valued by R50, while the probabilistic angle inequality
is exactly R49. No independence and no finite-state restriction.
-/

namespace CF.P01

open MeasureTheory

/-- A finite product of real numbers in [0,1] also lies in [0,1]. -/
theorem finite_product_real_unit_interval
    {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ 1 := by
  classical
  have hAll : ∀ u : Finset ι,
      (∀ i ∈ u, 0 ≤ f i ∧ f i ≤ 1) →
      (0 ≤ (∏ i ∈ u, f i) ∧ (∏ i ∈ u, f i) ≤ 1) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert a u hnot ih =>
        intro h
        have ha : 0 ≤ f a ∧ f a ≤ 1 :=
          h a (Finset.mem_insert_self a u)
        have hu : ∀ i ∈ u, 0 ≤ f i ∧ f i ≤ 1 :=
          fun i hi => h i (Finset.mem_insert_of_mem hi)
        have hSub := ih hu
        rw [Finset.prod_insert hnot]
        constructor
        · exact mul_nonneg ha.1 hSub.1
        · calc
            f a * (∏ i ∈ u, f i) ≤ (1 : ℝ) * 1 :=
              mul_le_mul ha.2 hSub.2 hSub.1 (by norm_num)
            _ = 1 := by norm_num
  exact hAll s hf

/-- General finite non-saturated upper bound with normalized complex
    marginal means. The joint coupling remains completely arbitrary. -/
theorem finite_profile_unsaturated_upper
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (Z : ι → Ω → ℂ) (θ : ι → ℝ)
    (hMeas : ∀ i ∈ s, Measurable (Z i))
    (hBound : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hAngle : ∀ i ∈ s, 0 ≤ θ i ∧ 0 ≤ Real.cos (θ i))
    (hMean : ∀ i ∈ s,
      (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ))
    (hTotal : (∑ i ∈ s, θ i) ≤ Real.pi) :
    ‖(∫ ω, ∏ i ∈ s, Z i ω ∂μ) -
      ((∏ i ∈ s, Real.cos (θ i) : ℝ) : ℂ)‖ ≤
        (∏ i ∈ s, Real.cos (θ i)) -
          Real.cos (∑ i ∈ s, θ i) := by
  classical
  have hAll : ∀ u : Finset ι,
      (∀ i ∈ u, Measurable (Z i)) →
      (∀ i ∈ u, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) →
      (∀ i ∈ u, 0 ≤ θ i ∧ 0 ≤ Real.cos (θ i)) →
      (∀ i ∈ u, (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ)) →
      ((∑ i ∈ u, θ i) ≤ Real.pi) →
      (‖(∫ ω, ∏ i ∈ u, Z i ω ∂μ) -
          ((∏ i ∈ u, Real.cos (θ i) : ℝ) : ℂ)‖ ≤
            (∏ i ∈ u, Real.cos (θ i)) -
              Real.cos (∑ i ∈ u, θ i)) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _ _ _ _ _
        simp
    | @insert a u hnot ih =>
        intro hm hb hθ hmean hsum
        have hmU : ∀ i ∈ u, Measurable (Z i) :=
          fun i hi => hm i (Finset.mem_insert_of_mem hi)
        have hbU : ∀ i ∈ u, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1 :=
          fun i hi => hb i (Finset.mem_insert_of_mem hi)
        have hθU : ∀ i ∈ u, 0 ≤ θ i ∧ 0 ≤ Real.cos (θ i) :=
          fun i hi => hθ i (Finset.mem_insert_of_mem hi)
        have hmeanU : ∀ i ∈ u,
            (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ) :=
          fun i hi => hmean i (Finset.mem_insert_of_mem hi)
        have hθa : 0 ≤ θ a ∧ 0 ≤ Real.cos (θ a) :=
          hθ a (Finset.mem_insert_self a u)
        have hmeanA :
            (∫ ω, Z a ω ∂μ) = (Real.cos (θ a) : ℂ) :=
          hmean a (Finset.mem_insert_self a u)
        let R : ℝ := ∏ i ∈ u, Real.cos (θ i)
        let S : ℝ := ∑ i ∈ u, θ i
        let W : Ω → ℂ := fun ω => ∏ i ∈ u, Z i ω
        have hS0 : 0 ≤ S := by
          dsimp [S]
          exact Finset.sum_nonneg (fun i hi => (hθU i hi).1)
        have hSbound : S ≤ Real.pi := by
          dsimp [S]
          have hSum : (∑ i ∈ insert a u, θ i) =
              θ a + ∑ i ∈ u, θ i := Finset.sum_insert hnot
          rw [hSum] at hsum
          linarith [hθa.1]
        have hθS : θ a + S ≤ Real.pi := by
          simpa only [S, Finset.sum_insert hnot] using hsum
        have hRU : 0 ≤ R ∧ R ≤ 1 := by
          exact finite_product_real_unit_interval u
            (fun i => Real.cos (θ i))
            (fun i hi => ⟨(hθU i hi).2, Real.cos_le_one _⟩)
        have hW : Measurable W :=
          measurable_finite_complex_product u Z hmU
        have hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1 :=
          finite_complex_product_unitDisk μ u Z hbU
        have hPrev :
            ‖(∫ ω, W ω ∂μ) - (R : ℂ)‖ ≤
              R - Real.cos S := by
          simpa only [W, R, S] using
            (ih hmU hbU hθU hmeanU hSbound)
        have hStep := profile_unsaturated_probability_step
          μ W (Z a) hW (hm a (Finset.mem_insert_self a u))
          hBW (hb a (Finset.mem_insert_self a u))
          R (θ a) S hRU.1 hRU.2 hθa.1 hS0 hθa.2 hθS
          hmeanA hPrev
        simpa [W, R, S, Finset.prod_insert hnot,
          Finset.sum_insert hnot, mul_comm] using hStep
  exact hAll s hMeas hBound hAngle hMean hTotal

end CF.P01

end

-- Source: CF/P01/SaturationUpper.lean
section

/-!
# P01 R52 — universal upper bound in the saturated regime

Every measurable unit-disk coupling, with arbitrary dependence, obeys
  norm( E product Z_i - product E Z_i )
    <= 1 + product norm(E Z_i).
For angle sum >= pi, this is precisely the required R+1 upper
bound of P01 thm:profile. The separate saturated attainability
problem is NOT inferred from this inequality.
-/

namespace CF.P01

open MeasureTheory

/-- Universal triangle upper bound for any finite dependent unit-disk
    family on a probability space. -/
theorem finite_profile_saturated_upper
    {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (Z : ι → Ω → ℂ)
    (hMeas : ∀ i ∈ s, Measurable (Z i))
    (hB : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖(∫ ω, ∏ i ∈ s, Z i ω ∂μ) -
        (∏ i ∈ s, (∫ ω, Z i ω ∂μ))‖ ≤
      1 + ∏ i ∈ s, ‖∫ ω, Z i ω ∂μ‖ := by
  have hProd :
      ‖∫ ω, ∏ i ∈ s, Z i ω ∂μ‖ ≤ 1 :=
    finite_complex_product_mean_norm_le_one μ s Z hMeas hB
  calc
    ‖(∫ ω, ∏ i ∈ s, Z i ω ∂μ) -
        (∏ i ∈ s, (∫ ω, Z i ω ∂μ))‖ ≤
      ‖∫ ω, ∏ i ∈ s, Z i ω ∂μ‖ +
        ‖∏ i ∈ s, (∫ ω, Z i ω ∂μ)‖ :=
      norm_sub_le _ _
    _ ≤ 1 + ∏ i ∈ s, ‖∫ ω, Z i ω ∂μ‖ := by
      rw [norm_prod]
      linarith only [hProd]

/-- The same inequality for the P01 factorization defect indexed by Fin d. -/
theorem profile_saturated_triangle_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i : Fin d, Measurable (Z i))
    (hB : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖factorizationDefect μ Z‖ ≤
      1 + ∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖ := by
  unfold factorizationDefect
  exact finite_profile_saturated_upper μ Finset.univ Z
    (fun i _ => hMeas i) (fun i _ => hB i)

end CF.P01

end

-- Source: CF/P01/TrigonometricWitness.lean
section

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

end

-- Source: CF/P01/BernoulliWitness.lean
section

/-!
# FORM P01 R37 — the common fair sign as a genuine probability measure

The previous `fairAverage` was only an arithmetic two-point mean.
Here it becomes an actual Bochner integral over the uniform Bernoulli
measure on Bool. Thus the cosine-marginal and cosine-product identities
are true probability expectations, not just finite algebraic formulas.

Source: P01 `thm:profile`, unsaturated equality witness.
This is not a proof of the global profile upper bound.
-/

namespace CF.P01

open MeasureTheory ProbabilityTheory

/-- The equal-mass Bernoulli measure on two possible common signs. -/
noncomputable def fairCoin : Measure Bool :=
  bernoulliMeasure true false
    (⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ : unitInterval)

/-- The expectation is precisely the arithmetic mean of two states. -/
theorem fairCoin_integral (f : Bool → ℂ) :
    (∫ b, f b ∂fairCoin) = fairAverage f := by
  unfold fairCoin
  rw [integral_bernoulliMeasure]
  simp only [fairAverage]
  norm_num [Complex.real_smul]
  ring

/-- Mean of each unit-modulus coordinate under one shared fair sign. -/
theorem fairCoin_angular_marginal {d : ℕ}
    (θ : Fin d → ℝ) (j : Fin d) :
    (∫ b, angularCommonSign θ b j ∂fairCoin) =
      (Real.cos (θ j) : ℂ) := by
  rw [fairCoin_integral]
  exact angularCommonSign_marginal θ j

/-- The expectation of the entire product is cos of the angle sum. -/
theorem fairCoin_angular_joint {d : ℕ}
    (θ : Fin d → ℝ) :
    (∫ b, ∏ j : Fin d, angularCommonSign θ b j ∂fairCoin) =
      (Real.cos (∑ j : Fin d, θ j) : ℂ) := by
  rw [fairCoin_integral]
  exact angularCommonSign_joint θ

/-- Exact complex factorization defect of the common-sign coupling,
    now using probability integration rather than `fairAverage`. -/
theorem fairCoin_angular_defect {d : ℕ}
    (θ : Fin d → ℝ) :
    factorizationDefect fairCoin (fun j b => angularCommonSign θ b j) =
      (Real.cos (∑ j : Fin d, θ j) : ℂ) -
        ∏ j : Fin d, (Real.cos (θ j) : ℂ) := by
  unfold factorizationDefect
  rw [fairCoin_angular_joint]
  simp_rw [fairCoin_angular_marginal]

end CF.P01

end

-- Source: CF/P01/UnsaturatedAttainment.lean
section

/-!
# P01 R53 — common-sign attainment in every unsaturated dimension

For theta_i >= 0, cos(theta_i) >= 0, and sum theta_i <= pi,
the product of the individual cosine means is at least the
cosine of the total angle. Hence the common fair-sign probability
coupling from R37 has exactly the positive sharp profile deficit.

The proof is finite induction plus the cosine addition identity.
There is no numerical search or finite enumeration of couplings.
-/

namespace CF.P01

open MeasureTheory

/-- The product of nonnegative individual cosines dominates the
    cosine of the sum of nonnegative angles in the unsaturated range. -/
theorem finite_cos_product_ge_cos_sum
    {ι : Type*} (s : Finset ι) (θ : ι → ℝ)
    (hθ : ∀ i ∈ s, 0 ≤ θ i)
    (hc : ∀ i ∈ s, 0 ≤ Real.cos (θ i))
    (hS : (∑ i ∈ s, θ i) ≤ Real.pi) :
    Real.cos (∑ i ∈ s, θ i) ≤
      ∏ i ∈ s, Real.cos (θ i) := by
  classical
  have hAll : ∀ u : Finset ι,
      (∀ i ∈ u, 0 ≤ θ i) →
      (∀ i ∈ u, 0 ≤ Real.cos (θ i)) →
      ((∑ i ∈ u, θ i) ≤ Real.pi) →
      Real.cos (∑ i ∈ u, θ i) ≤
        ∏ i ∈ u, Real.cos (θ i) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _ _ _
        simp
    | @insert a u hnot ih =>
        intro hθu hcu htot
        have ha0 : 0 ≤ θ a :=
          hθu a (Finset.mem_insert_self a u)
        have hca : 0 ≤ Real.cos (θ a) :=
          hcu a (Finset.mem_insert_self a u)
        have hsubθ : ∀ i ∈ u, 0 ≤ θ i :=
          fun i hi => hθu i (Finset.mem_insert_of_mem hi)
        have hsubc : ∀ i ∈ u, 0 ≤ Real.cos (θ i) :=
          fun i hi => hcu i (Finset.mem_insert_of_mem hi)
        have hsum0 : 0 ≤ ∑ i ∈ u, θ i :=
          Finset.sum_nonneg (fun i hi => hsubθ i hi)
        rw [Finset.sum_insert hnot] at htot
        have hsubπ : (∑ i ∈ u, θ i) ≤ Real.pi := by
          linarith
        have haπ : θ a ≤ Real.pi := by linarith
        have hsinA : 0 ≤ Real.sin (θ a) :=
          Real.sin_nonneg_of_nonneg_of_le_pi ha0 haπ
        have hsinU : 0 ≤ Real.sin (∑ i ∈ u, θ i) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hsum0 hsubπ
        have hPrev := ih hsubθ hsubc hsubπ
        have hProdBound :
            Real.cos (θ a) * Real.cos (∑ i ∈ u, θ i) ≤
              Real.cos (θ a) *
                (∏ i ∈ u, Real.cos (θ i)) :=
          mul_le_mul_of_nonneg_left hPrev hca
        rw [Finset.prod_insert hnot, Finset.sum_insert hnot]
        rw [Real.cos_add]
        nlinarith [mul_nonneg hsinA hsinU, hProdBound]
  exact hAll s hθ hc hS

/-- The actual common fair-sign coupling attains the exact
    non-saturated finite-dimensional cosine profile. -/
theorem common_sign_profile_attained
    {d : ℕ} (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i)
    (hc : ∀ i, 0 ≤ Real.cos (θ i))
    (hS : (∑ i : Fin d, θ i) ≤ Real.pi) :
    ‖factorizationDefect fairCoin
      (fun j b => angularCommonSign θ b j)‖ =
      (∏ j : Fin d, Real.cos (θ j)) -
        Real.cos (∑ j : Fin d, θ j) := by
  have hge : Real.cos (∑ j : Fin d, θ j) ≤
      ∏ j : Fin d, Real.cos (θ j) :=
    finite_cos_product_ge_cos_sum Finset.univ θ
      (fun i _ => hθ i) (fun i _ => hc i) hS
  have hCast :
      (∏ j : Fin d, (Real.cos (θ j) : ℂ)) =
        ((∏ j : Fin d, Real.cos (θ j) : ℝ) : ℂ) := by
    norm_cast
  rw [fairCoin_angular_defect, hCast]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonpos (by linarith only [hge])]
  ring

end CF.P01

end

-- Source: CF/P01/PhaseAlignment.lean
section

/-!
# P01 R33: explicit unit-phase normalization of complex marginals

P01 thm:profile (lines 110-112). The multiplier |m|/m, with value 1 at
m=0, rotates m to its nonnegative real modulus and has unit norm.
No arbitrary branch of complex argument is needed.
-/

namespace CF.P01

open MeasureTheory

noncomputable def alignPhase (m : ℂ) : ℂ :=
  if m = 0 then 1 else (‖m‖ : ℂ) / m

theorem alignPhase_mul (m : ℂ) :
    alignPhase m * m = (‖m‖ : ℂ) := by
  by_cases hm : m = 0
  · simp [alignPhase, hm]
  · simp only [alignPhase, if_neg hm]
    field_simp [hm] <;> ring

theorem alignPhase_norm (m : ℂ) : ‖alignPhase m‖ = 1 := by
  by_cases hm : m = 0
  · simp [alignPhase, hm]
  · have hnorm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
    calc
      ‖alignPhase m‖ = ‖(‖m‖ : ℂ)‖ / ‖m‖ := by
        simp [alignPhase, hm, norm_div]
      _ = ‖m‖ / ‖m‖ := by simp
      _ = 1 := div_self hnorm

/-- Each marginal can be independently aligned to the positive real axis. -/
theorem alignPhase_integral
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ℂ) :
    (∫ ω, alignPhase (∫ u, Z u ∂μ) * Z ω ∂μ) =
      (‖∫ u, Z u ∂μ‖ : ℂ) := by
  rw [integral_const_mul]
  exact alignPhase_mul _

/-- All mean phases can be normalized without altering the modulus
    of the complex factorization defect. -/
theorem alignPhase_defect_norm
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Z : Fin d → Ω → ℂ) :
    ‖factorizationDefect μ
      (fun j ω => alignPhase (∫ u, Z j u ∂μ) * Z j ω)‖ =
      ‖factorizationDefect μ Z‖ := by
  exact factorizationDefect_rotate_norm μ
    (fun j => alignPhase (∫ u, Z j u ∂μ)) Z
    (fun j => alignPhase_norm _)

end CF.P01

end

-- Source: CF/P01/UnsaturatedGeneralUpper.lean
section

/-!
# P01 R54 — sharp unsaturated upper bound for arbitrary complex means

The R51 finite induction was proved after normalizing every
complex marginal mean to its real nonnegative modulus. This module
removes that normalization assumption. Each coordinate is rotated by
alignPhase(E Z_i); its mean becomes its original modulus, while
the norm of the full factorization defect is preserved by R31.

The resulting upper bound is the source P01 thm:profile upper
bound for every finite dimension with total arccos angle <= pi.
-/

namespace CF.P01

open MeasureTheory

/-- Source P01 non-saturated upper bound, all finite dimensions,
    arbitrary probability spaces and arbitrary dependence, without
    assuming real or nonzero complex coordinate means. -/
theorem profile_unsaturated_general_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i : Fin d, Measurable (Z i))
    (hB : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hTotal :
      (∑ i : Fin d, Real.arccos ‖∫ ω, Z i ω ∂μ‖) ≤ Real.pi) :
    ‖factorizationDefect μ Z‖ ≤
      (∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖) -
        Real.cos (∑ i : Fin d,
          Real.arccos ‖∫ ω, Z i ω ∂μ‖) := by
  let m : Fin d → ℂ := fun i => ∫ ω, Z i ω ∂μ
  let θ : Fin d → ℝ := fun i => Real.arccos ‖m i‖
  let a : Fin d → ℂ := fun i => alignPhase (m i)
  let W : Fin d → Ω → ℂ := fun i ω => a i * Z i ω
  have hInt (i : Fin d) : Integrable (Z i) μ :=
    unitDisk_integrable μ (Z i) (hMeas i) (hB i)
  have hMeanBound (i : Fin d) : ‖m i‖ ≤ 1 :=
    complex_mean_norm_le_one μ (Z i) (hInt i) (hB i)
  have hCos (i : Fin d) : Real.cos (θ i) = ‖m i‖ := by
    dsimp [θ]
    exact Real.cos_arccos (by linarith [norm_nonneg (m i)])
      (hMeanBound i)
  have hAngle : ∀ i : Fin d,
      0 ≤ θ i ∧ 0 ≤ Real.cos (θ i) := by
    intro i
    refine ⟨Real.arccos_nonneg _, ?_⟩
    rw [hCos i]
    exact norm_nonneg _
  have hWmeas : ∀ i : Fin d, Measurable (W i) := by
    intro i
    change Measurable (fun ω => alignPhase (m i) * Z i ω)
    exact measurable_const.mul (hMeas i)
  have hWbound : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖W i ω‖ ≤ 1 := by
    intro i
    filter_upwards [hB i] with ω hi
    change ‖alignPhase (m i) * Z i ω‖ ≤ 1
    simpa only [norm_mul, alignPhase_norm, one_mul] using hi
  have hWmean : ∀ i : Fin d,
      (∫ ω, W i ω ∂μ) = (Real.cos (θ i) : ℂ) := by
    intro i
    change (∫ ω, alignPhase (m i) * Z i ω ∂μ) =
      (Real.cos (θ i) : ℂ)
    rw [alignPhase_integral]
    exact congrArg (fun x : ℝ => (x : ℂ)) (hCos i).symm
  have hTotal' : (∑ i : Fin d, θ i) ≤ Real.pi := by
    simpa only [θ, m] using hTotal
  have hUpper := finite_profile_unsaturated_upper μ
    Finset.univ W θ
    (fun i _ => hWmeas i)
    (fun i _ => hWbound i)
    (fun i _ => hAngle i)
    (fun i _ => hWmean i)
    hTotal'
  have hCast :
      (∏ i : Fin d, (Real.cos (θ i) : ℂ)) =
        ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by
    norm_cast
  have hDef :
      factorizationDefect μ W =
        (∫ ω, ∏ i : Fin d, W i ω ∂μ) -
          ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by
    unfold factorizationDefect
    simp_rw [hWmean]
    rw [hCast]
  have hUpperW : ‖factorizationDefect μ W‖ ≤
      (∏ i : Fin d, Real.cos (θ i)) -
        Real.cos (∑ i : Fin d, θ i) := by
    rw [hDef]
    simpa only using hUpper
  have hInv : ‖factorizationDefect μ W‖ =
      ‖factorizationDefect μ Z‖ := by
    exact factorizationDefect_rotate_norm μ a Z
      (fun i => alignPhase_norm (m i))
  have hProduct :
      (∏ i : Fin d, Real.cos (θ i)) =
        ∏ i : Fin d, ‖m i‖ := by
    apply Finset.prod_congr rfl
    intro i hi
    exact hCos i
  calc
    ‖factorizationDefect μ Z‖ =
        ‖factorizationDefect μ W‖ := hInv.symm
    _ ≤ (∏ i : Fin d, Real.cos (θ i)) -
        Real.cos (∑ i : Fin d, θ i) := hUpperW
    _ = (∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖) -
        Real.cos (∑ i : Fin d,
          Real.arccos ‖∫ ω, Z i ω ∂μ‖) := by
      rw [hProduct]

end CF.P01

end

-- Source: CF/P01/UnsaturatedProfileSharp.lean
section

/-!
# P01 R55 — source-level sharp profile in the non-saturated region

For arbitrary d and prescribed real mean moduli r_i in [0,1]
with sum arccos(r_i) <= pi, the universal upper bound holds for
every joint coupling of measurable complex unit-disk coordinates.
An explicit common-sign Bernoulli coupling attains the exact
value. These are the two halves of the original P01 thm:profile
before the saturated region and the convex splitting argument.
-/

namespace CF.P01

open MeasureTheory

/-- Sharp universal P01 upper bound with prescribed mean moduli
    in the full non-saturated region, no independence assumption. -/
theorem profile_unsaturated_prescribed_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hMeas : ∀ i : Fin d, Measurable (Z i))
    (hB : ∀ i : Fin d, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i : Fin d, ‖∫ ω, Z i ω ∂μ‖ = r i)
    (hSum : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    ‖factorizationDefect μ Z‖ ≤
      (∏ i : Fin d, r i) -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  have hTotal :
      (∑ i : Fin d, Real.arccos ‖∫ ω, Z i ω ∂μ‖) ≤ Real.pi := by
    simpa only [hMean] using hSum
  have h := profile_unsaturated_general_upper μ Z hMeas hB hTotal
  simpa only [hMean] using h

/-- Exact attainment in the complete non-saturated region,
    by a genuine common-sign probability measure on Bool. -/
theorem profile_unsaturated_prescribed_witness
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i : Fin d, 0 ≤ r i ∧ r i ≤ 1)
    (hSum : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    ∃ W : Fin d → Bool → ℂ,
      (∀ (i : Fin d) (b : Bool), ‖W i b‖ = 1) ∧
      (∀ i : Fin d, (∫ b, W i b ∂fairCoin) = (r i : ℂ)) ∧
      ‖factorizationDefect fairCoin W‖ =
        (∏ i : Fin d, r i) -
          Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  let θ : Fin d → ℝ := fun i => Real.arccos (r i)
  have hθ0 : ∀ i : Fin d, 0 ≤ θ i :=
    fun i => Real.arccos_nonneg _
  have hCos : ∀ i : Fin d, Real.cos (θ i) = r i := by
    intro i
    exact Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  have hCos0 : ∀ i : Fin d, 0 ≤ Real.cos (θ i) := by
    intro i
    rw [hCos i]
    exact (hr i).1
  have hSumθ : (∑ i : Fin d, θ i) ≤ Real.pi := hSum
  refine ⟨(fun i b => angularCommonSign θ b i), ?_, ?_, ?_⟩
  · intro i b
    exact angularCommonSign_norm_one θ b i
  · intro i
    rw [fairCoin_angular_marginal]
    exact congrArg (fun x : ℝ => (x : ℂ)) (hCos i)
  · have hAtt := common_sign_profile_attained θ hθ0 hCos0 hSumθ
    simp_rw [hCos] at hAtt
    exact hAtt

end CF.P01

end

-- Source: CF/P01/SaturationBoundary.lean
section

/-!
# FORM P01 R56 — exact product-minus-one boundary witness

When the total angle sum equals pi, the existing common fair-sign
coupling realizes every cosine marginal and its product is -1
POINTWISE (not merely in expectation). This is the source P01
saturation boundary case and the base of convex splitting.

No finite exhaustive computation or additional kernel principle.
-/

namespace CF.P01

open MeasureTheory

/-- Positive pi corresponds to the phase -1 on the circle. -/
theorem angularPhase_pi :
    angularPhase Real.pi = (-1 : ℂ) := by
  simpa [angularPhase] using (Complex.exp_pi_mul_I)

/-- Negating an angle inverts its complex phase. -/
theorem angularPhase_neg (θ : ℝ) :
    angularPhase (-θ) = (angularPhase θ)⁻¹ := by
  unfold angularPhase
  have h : (((-θ : ℝ) : ℂ) * Complex.I) =
      -(((θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg]

theorem angularPhase_neg_pi :
    angularPhase (-Real.pi) = (-1 : ℂ) := by
  rw [angularPhase_neg, angularPhase_pi]
  norm_num

/-- The common fair-sign product is -1 in *both* states when
    the total angle is exactly pi. -/
theorem angularCommonSign_product_neg_one
    {d : ℕ} (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi)
    (b : Bool) :
    (∏ i : Fin d, angularCommonSign θ b i) = (-1 : ℂ) := by
  cases b with
  | false =>
      change (∏ i : Fin d, angularPhase (-θ i)) = (-1 : ℂ)
      rw [angularPhase_prod, Finset.sum_neg_distrib, hSum]
      exact angularPhase_neg_pi
  | true =>
      change (∏ i : Fin d, angularPhase (θ i)) = (-1 : ℂ)
      rw [angularPhase_prod, hSum]
      exact angularPhase_pi

/-- Analytic source boundary realization as a genuine
    probability-space coupling on Bool, not an arithmetic proxy. -/
theorem saturated_boundary_witness
    {d : ℕ} (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi) :
    ∃ W : Fin d → Bool → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂fairCoin) =
        (Real.cos (θ i) : ℂ)) ∧
      (∀ b, (∏ i : Fin d, W i b) = (-1 : ℂ)) := by
  refine ⟨(fun i b => angularCommonSign θ b i), ?_, ?_, ?_⟩
  · intro i b
    exact angularCommonSign_norm_one θ b i
  · intro i
    exact fairCoin_angular_marginal θ i
  · intro b
    exact angularCommonSign_product_neg_one θ hSum b

end CF.P01

end

-- Source: CF/P01/SaturationSlice.lean
section

/-!
# FORM P01 R57 — exact analytic one-coordinate saturation splitting

This module gives an explicit (not searched) geometric endpoint in the
saturated P01 domain. Let B be the sum of all OTHER arccos angles.
For 0 < r < 1 with B + arccos r >= pi, necessarily B > pi/2.
The new upper endpoint is

  cap(B) = 1                     if B >= pi
         = cos(pi-B)             if B < pi.

It lies in (0,1], contains r below it, and makes the upper
endpoint either a cube face or the angle-sum boundary.
The lower endpoint is coordinate 0. The splitting weight
lambda = r/cap(B) is therefore intrinsic.
-/

namespace CF.P01

/-- Natural upper endpoint for the one-coordinate saturated slice. -/
noncomputable def saturationCap (B : ℝ) : ℝ :=
  if Real.pi ≤ B then 1 else Real.cos (Real.pi - B)

/-- A fractional coordinate in the saturated set forces the
    sum of all other angles to exceed pi/2. -/
theorem saturated_remaining_angle_gt_half_pi
    (B r : ℝ) (hr : 0 < r)
    (hSat : Real.pi ≤ B + Real.arccos r) :
    Real.pi / 2 < B := by
  have hθ : Real.arccos r < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr hr
  linarith

/-- The saturated cap is always strictly positive and at most 1
    once the other coordinates have total angle above pi/2. -/
theorem saturationCap_pos_le_one
    (B : ℝ) (hB : Real.pi / 2 < B) :
    0 < saturationCap B ∧ saturationCap B ≤ 1 := by
  by_cases htop : Real.pi ≤ B
  · simp [saturationCap, htop]
  · have hBπ : B < Real.pi := lt_of_not_ge htop
    have hangle : Real.pi - B ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    have hc : 0 < Real.cos (Real.pi - B) :=
      Real.cos_pos_of_mem_Ioo hangle
    simp only [saturationCap, if_neg htop]
    exact ⟨hc, Real.cos_le_one _⟩

/-- Every saturated original coordinate is below the explicit cap. -/
theorem saturationCap_ge_coordinate
    (B r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hSat : Real.pi ≤ B + Real.arccos r) :
    r ≤ saturationCap B := by
  by_cases htop : Real.pi ≤ B
  · simpa [saturationCap, htop] using hr1
  · have hBπ : B < Real.pi := lt_of_not_ge htop
    have hangle0 : 0 ≤ Real.pi - B := by linarith
    have hangle_le : Real.pi - B ≤ Real.arccos r := by linarith
    have hθπ : Real.arccos r ≤ Real.pi :=
      Real.arccos_le_pi _
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      hangle0 hθπ hangle_le
    have hcosr : Real.cos (Real.arccos r) = r :=
      Real.cos_arccos (by linarith) hr1
    rw [hcosr] at hcos
    simpa only [saturationCap, if_neg htop] using hcos

/-- The upper endpoint is either at coordinate 1, or lies exactly
    on the angle-sum-pi saturation boundary. -/
theorem saturationCap_endpoint
    (B : ℝ) (hB : Real.pi / 2 < B) :
    (Real.pi ≤ B ∧ saturationCap B = 1) ∨
      (B < Real.pi ∧
        B + Real.arccos (saturationCap B) = Real.pi) := by
  by_cases htop : Real.pi ≤ B
  · exact Or.inl ⟨htop, by simp [saturationCap, htop]⟩
  · right
    have hlt : B < Real.pi := lt_of_not_ge htop
    have hzero : 0 ≤ Real.pi - B := by linarith
    have hpi : Real.pi - B ≤ Real.pi := by
      linarith [Real.pi_pos]
    have hc : saturationCap B = Real.cos (Real.pi - B) := by
      simp [saturationCap, htop]
    rw [hc, Real.arccos_cos hzero hpi]
    exact ⟨hlt, by ring⟩

/-- Every slice with other-angle sum >= pi/2 remains saturated
    at coordinate zero. -/
theorem saturation_zero_endpoint
    (B : ℝ) (hB : Real.pi / 2 ≤ B) :
    Real.pi ≤ B + Real.arccos (0 : ℝ) := by
  rw [Real.arccos_zero]
  linarith

/-- Exact one-coordinate convex splitting of a fractional saturated
    point, with a natural coefficient r/cap(B). Continuing on the
    upper endpoint either reaches the angle boundary or a cube face. -/
theorem saturation_coordinate_split
    (B r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hSat : Real.pi ≤ B + Real.arccos r) :
    ∃ c weight : ℝ,
      0 < c ∧ c ≤ 1 ∧
      0 ≤ weight ∧ weight ≤ 1 ∧
      r = weight * c + (1 - weight) * 0 ∧
      Real.pi ≤ B + Real.arccos (0 : ℝ) ∧
      ((Real.pi ≤ B ∧ c = 1) ∨
        (B < Real.pi ∧ B + Real.arccos c = Real.pi)) := by
  have hB : Real.pi / 2 < B :=
    saturated_remaining_angle_gt_half_pi B r hr0 hSat
  let c := saturationCap B
  have hc : 0 < c ∧ c ≤ 1 := saturationCap_pos_le_one B hB
  have hrc : r ≤ c :=
    saturationCap_ge_coordinate B r hr0.le hr1.le hSat
  refine ⟨c, r / c, hc.1, hc.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg hr0.le hc.1.le
  · exact (div_le_one hc.1).mpr hrc
  · field_simp [ne_of_gt hc.1]
    ring
  · exact saturation_zero_endpoint B hB.le
  · exact saturationCap_endpoint B hB

end CF.P01

end

-- Source: CF/P01/SaturationParity.lean
section

/-!
# P01 R58 — finite-sign parity construction, cube-vertex algebra

For any finite nonempty index type, one can choose unit-circle signs
on a finite Boolean product so that their product is constantly -1.
The distinguished coordinate is minus the product of all other signs.
This is the algebraic core of the saturated cube-vertex witness.
The probability measure, marginal mean zero and ambient embedding
are separate logical steps.

No enumeration of states and no numerical certificates.
-/

namespace CF.P01

/-- A fair Boolean state interpreted as a complex sign. -/
def paritySign (b : Bool) : ℂ := if b then 1 else -1

theorem paritySign_sq (b : Bool) :
    paritySign b * paritySign b = 1 := by
  cases b <;> norm_num [paritySign]

theorem paritySign_norm (b : Bool) :
    ‖paritySign b‖ = 1 := by
  cases b <;> simp [paritySign]

/-- Product of all signs except the distinguished coordinate. -/
noncomputable def parityAux
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) : ℂ :=
  ∏ i : ι, (if i = i0 then (1 : ℂ) else paritySign (b i))

theorem parityAux_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) :
    parityAux i0 b * parityAux i0 b = 1 := by
  unfold parityAux
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  by_cases h : i = i0
  · simp [h]
  · simpa [h] using paritySign_sq (b i)

theorem parityAux_norm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) :
    ‖parityAux i0 b‖ = 1 := by
  have h := congrArg norm (parityAux_sq i0 b)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (parityAux i0 b)]

/-- A parity-constrained vector of complex unit signs. -/
noncomputable def parityCoupling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) (i : ι) : ℂ :=
  if i = i0 then -parityAux i0 b else paritySign (b i)

theorem parityCoupling_norm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) (i : ι) :
    ‖parityCoupling i0 b i‖ = 1 := by
  by_cases h : i = i0
  · simp [parityCoupling, h, parityAux_norm_one]
  · simp [parityCoupling, h, paritySign_norm]

/-- The product is literally -1 at each atom, for any finite number
    of sign coordinates; this is not merely an expectation identity. -/
theorem parityCoupling_product_neg_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) :
    (∏ i : ι, parityCoupling i0 b i) = (-1 : ℂ) := by
  let Q : ℂ := parityAux i0 b
  have hQ : Q * Q = 1 := parityAux_sq i0 b
  calc
    (∏ i : ι, parityCoupling i0 b i) =
        (∏ i : ι,
          (if i = i0 then -Q else (1 : ℂ)) *
          (if i = i0 then (1 : ℂ) else paritySign (b i))) := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases h : i = i0
        · simp [parityCoupling, h, Q]
        · simp [parityCoupling, h]
    _ = (∏ i : ι, if i = i0 then -Q else (1 : ℂ)) * Q := by
      rw [Finset.prod_mul_distrib]
      rfl
    _ = (-Q) * Q := by
      rw [Fintype.prod_ite_eq']
    _ = (-1 : ℂ) := by
      calc
        (-Q) * Q = -(Q * Q) := by ring
        _ = -1 := by rw [hQ]

end CF.P01

end

-- Source: CF/P01/SaturationParityProbability.lean
section

/-!
# FORM P01 R59 — independent fair signs and the all-zero cube vertex

Use the genuine finite product probability measure of independent fair
Boolean coordinates. The parity-coupled last sign from R58 also has
mean zero, provided at least one other fair coordinate exists.
All coordinates are unit-modulus and their product is -1 pointwise.

This is the exact all-zero-mean cube-vertex mechanism in source
P01, rather than a finite-state numerical calculation.
-/

namespace CF.P01

open MeasureTheory

/-- Independent fair Boolean coordinates indexed by any finite type. -/
noncomputable def parityProbability
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure (ι → Bool) :=
  Measure.pi (fun _ : ι => fairCoin)

/-- The ordinary sign has mean zero under the fair Bernoulli law. -/
theorem paritySign_integral_zero :
    (∫ b : Bool, paritySign b ∂fairCoin) = 0 := by
  rw [fairCoin_integral]
  norm_num [fairAverage, paritySign]

/-- The product of independent fair signs, with one distinguished
    factor replaced by 1, has mean zero when another index exists. -/
theorem parityAux_integral_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 i1 : ι) (hDistinct : i1 ≠ i0) :
    (∫ b : ι → Bool, parityAux i0 b ∂parityProbability) = 0 := by
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  have hProd :
      (∫ b : ι → Bool, parityAux i0 b ∂parityProbability) =
        ∏ i : ι,
          (∫ x : Bool, (if i = i0 then (1 : ℂ) else paritySign x)
            ∂fairCoin) := by
    unfold parityAux parityProbability
    exact integral_fintype_prod_eq_prod
      (f := fun i (x : Bool) =>
        if i = i0 then (1 : ℂ) else paritySign x)
      (μ := fun _ : ι => fairCoin)
  rw [hProd]
  apply Finset.prod_eq_zero (Finset.mem_univ i1)
  simp [hDistinct, paritySign_integral_zero]

/-- Every coordinate, including the parity-corrected final one, has
    zero mean, without any assumption of independent output signs. -/
theorem parityCoupling_integral_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 i1 : ι) (hDistinct : i1 ≠ i0) (i : ι) :
    (∫ b : ι → Bool, parityCoupling i0 b i ∂parityProbability) = 0 := by
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  by_cases h : i = i0
  · subst i
    simp only [parityCoupling, if_pos rfl, ite_true]
    rw [integral_neg, parityAux_integral_zero i0 i1 hDistinct]
    simp
  · have hEval :
        (∫ b : ι → Bool, paritySign (b i) ∂parityProbability) =
          (∫ x : Bool, paritySign x ∂fairCoin) := by
      unfold parityProbability
      exact integral_comp_eval (μ := fun _ : ι => fairCoin)
        (i := i) (f := paritySign) (by fun_prop)
    simp only [parityCoupling, if_neg h]
    rw [hEval, paritySign_integral_zero]

/-- An actual probability law with all zero marginal means, unit
    coordinate moduli and almost-sure product -1. -/
theorem all_zero_saturated_vertex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 i1 : ι) (hDistinct : i1 ≠ i0) :
    ∃ W : ι → (ι → Bool) → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂parityProbability) = (0 : ℂ)) ∧
      (∀ b, (∏ i : ι, W i b) = (-1 : ℂ)) := by
  refine ⟨(fun i b => parityCoupling i0 b i), ?_, ?_, ?_⟩
  · intro i b
    exact parityCoupling_norm_one i0 b i
  · intro i
    exact parityCoupling_integral_zero i0 i1 hDistinct i
  · intro b
    exact parityCoupling_product_neg_one i0 b

end CF.P01

end

-- Source: CF/P01/SaturationCubeVertex.lean
section

/-!
# P01 R60 — arbitrary saturated 0/1 cube vertices

Take any finite set of coordinates whose prescribed mean is zero,
with at least two such coordinates. All remaining means are one.
The probability space is the finite product of independent fair
Boolean signs indexed by the zero coordinates. On the zero subset,
use the parity coupling from R59; on its complement, set the
coordinate identically one.

The resulting means are exactly 0/1, all coordinate moduli equal
one and the entire product is identically -1. This is the second
base case of P01's saturated convex splitting.
-/

namespace CF.P01

open MeasureTheory

/-- Extend the parity coupling on the zero-mean coordinate subtype
    by constant one on all other coordinates. -/
noncomputable def cubeVertexCoupling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 : ι) (hi0 : zero i0)
    (b : {i : ι // zero i} → Bool) (i : ι) : ℂ :=
  if hi : zero i then
    parityCoupling (⟨i0, hi0⟩ : {i : ι // zero i}) b ⟨i, hi⟩
  else 1

/-- Every coordinate stays on the complex unit circle. -/
theorem cubeVertexCoupling_norm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 : ι) (hi0 : zero i0)
    (b : {i : ι // zero i} → Bool) (i : ι) :
    ‖cubeVertexCoupling zero i0 hi0 b i‖ = 1 := by
  by_cases hi : zero i
  · simp only [cubeVertexCoupling, dif_pos hi]
    exact parityCoupling_norm_one ⟨i0, hi0⟩ b ⟨i, hi⟩
  · simp [cubeVertexCoupling, hi]

/-- Source P01 cube-vertex parity product is -1 POINTWISE. -/
theorem cubeVertexCoupling_product_neg_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 : ι) (hi0 : zero i0)
    (b : {i : ι // zero i} → Bool) :
    (∏ i : ι, cubeVertexCoupling zero i0 hi0 b i) = (-1 : ℂ) := by
  classical
  unfold cubeVertexCoupling
  rw [Fintype.prod_dite]
  simpa using
    (parityCoupling_product_neg_one (⟨i0, hi0⟩ :
      {i : ι // zero i}) b)

/-- The cube-vertex marginals are exactly zero on the chosen
    subset and exactly one off it, with real probability integration. -/
theorem cubeVertexCoupling_marginal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 i1 : ι)
    (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) (i : ι) :
    (∫ b : {i : ι // zero i} → Bool,
      cubeVertexCoupling zero i0 hi0 b i ∂parityProbability) =
      if zero i then (0 : ℂ) else 1 := by
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  haveI : IsProbabilityMeasure
      (parityProbability (ι := {i : ι // zero i})) := by
    unfold parityProbability
    infer_instance
  have hne' : (⟨i1, hi1⟩ : {i : ι // zero i}) ≠
      (⟨i0, hi0⟩ : {i : ι // zero i}) := by
    intro h
    exact hne (congrArg Subtype.val h)
  by_cases hi : zero i
  · simp only [cubeVertexCoupling, dif_pos hi, if_pos hi]
    exact parityCoupling_integral_zero
      (⟨i0, hi0⟩ : {i : ι // zero i})
      (⟨i1, hi1⟩ : {i : ι // zero i}) hne' ⟨i, hi⟩
  · simp [cubeVertexCoupling, hi]

/-- Every cube vertex with two or more zero coordinates has a
    genuine parity-based saturated coupling, not just an algebraic
    vector of target marginal means. -/
theorem saturated_cube_vertex_witness
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (zero : ι → Prop) [DecidablePred zero]
    (i0 i1 : ι) (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) :
    ∃ W : ι → ({i : ι // zero i} → Bool) → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂parityProbability) =
        if zero i then (0 : ℂ) else 1) ∧
      (∀ b, (∏ i : ι, W i b) = (-1 : ℂ)) := by
  refine ⟨(fun i b => cubeVertexCoupling zero i0 hi0 b i), ?_, ?_, ?_⟩
  · intro i b
    exact cubeVertexCoupling_norm_one zero i0 hi0 b i
  · intro i
    exact cubeVertexCoupling_marginal zero i0 i1 hi0 hi1 hne i
  · intro b
    exact cubeVertexCoupling_product_neg_one zero i0 hi0 b

end CF.P01

end

-- Source: CF/P01/SaturationRank.lean
section

/-!
# FORM P01 R61: a well-founded rank for saturated convex splitting

The scientific P01 saturation proof (lines 169-177) recursively
splits fractional coordinates and claims finite termination.
This module supplies the exact progress measure: the number of
coordinates strictly between zero and one. Replacing a fractional
coordinate by either cube-face endpoint 0 or 1 lowers this number.

The trigonometric cap from R57 is handled separately:
if the cap is less than one, it lies on the terminal angle-sum-pi
boundary; otherwise it is the face endpoint 1.
These facts provide the well-founded geometric recursion mechanism.
-/

namespace CF.P01

/-- Replace one coordinate of a real vector. -/
def replaceCoordinate {ι : Type*} [DecidableEq ι]
    (r : ι → ℝ) (j : ι) (c : ℝ) : ι → ℝ :=
  fun i => if i = j then c else r i

/-- The finite set of strictly fractional mean coordinates. -/
noncomputable def fractionalCoordinates
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) :
    Finset ι :=
  Finset.univ.filter (fun i => 0 < r i ∧ r i < 1)

/-- Replacing a coordinate with zero deletes it from the
    fractional set and leaves every other membership unchanged. -/
theorem fractionalCoordinates_replace_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι) :
    fractionalCoordinates (replaceCoordinate r j 0) =
      (fractionalCoordinates r).erase j := by
  classical
  ext i
  simp only [fractionalCoordinates, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase]
  by_cases h : i = j
  · subst i
    simp [replaceCoordinate]
  · simp [replaceCoordinate, h]

/-- Likewise, replacing a coordinate with one deletes it. -/
theorem fractionalCoordinates_replace_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι) :
    fractionalCoordinates (replaceCoordinate r j 1) =
      (fractionalCoordinates r).erase j := by
  classical
  ext i
  simp only [fractionalCoordinates, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase]
  by_cases h : i = j
  · subst i
    simp [replaceCoordinate]
  · simp [replaceCoordinate, h]

/-- A fractional coordinate is a member of the progress set. -/
theorem fractionalCoordinates_mem
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι)
    (hj0 : 0 < r j) (hj1 : r j < 1) :
    j ∈ fractionalCoordinates r := by
  classical
  simp [fractionalCoordinates, hj0, hj1]

/-- Setting a fractional coordinate to zero strictly decreases
    the rank. -/
theorem fractional_rank_decreases_at_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι)
    (hj0 : 0 < r j) (hj1 : r j < 1) :
    (fractionalCoordinates (replaceCoordinate r j 0)).card <
      (fractionalCoordinates r).card := by
  rw [fractionalCoordinates_replace_zero]
  exact Finset.card_erase_lt_of_mem
    (fractionalCoordinates_mem r j hj0 hj1)

/-- Setting a fractional coordinate to one also strictly
    decreases the rank. -/
theorem fractional_rank_decreases_at_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι)
    (hj0 : 0 < r j) (hj1 : r j < 1) :
    (fractionalCoordinates (replaceCoordinate r j 1)).card <
      (fractionalCoordinates r).card := by
  rw [fractionalCoordinates_replace_one]
  exact Finset.card_erase_lt_of_mem
    (fractionalCoordinates_mem r j hj0 hj1)

/-- At the vector level the one-coordinate scalar split is a
    genuine convex decomposition, not merely a statement about
    the selected coordinate. -/
theorem coordinate_convex_decomposition
    {ι : Type*} [DecidableEq ι]
    (r : ι → ℝ) (j : ι) (c w : ℝ)
    (hj : r j = w * c + (1 - w) * 0) :
    r = (fun i => w * replaceCoordinate r j c i +
      (1 - w) * replaceCoordinate r j 0 i) := by
  funext i
  by_cases hi : i = j
  · subst i
    simpa [replaceCoordinate] using hj
  · simp only [replaceCoordinate, if_neg hi]
    ring

end CF.P01

end

-- Source: CF/P01/SaturationVectorSplit.lean
section

/-!
# FORM P01 R62: global finite-vector saturation split

Combine the intrinsic one-coordinate endpoint construction R57 with
the strictly decreasing fractional-coordinate rank R61. Every
strictly fractional coordinate of a saturated vector can be split
into two saturated endpoints, one lying on a cube face at zero and
the other either on the cube face at one or on the angle-sum-pi
boundary. The decomposition is an exact vector convex identity.

This is the analytic termination mechanism for the remaining
probability-mixture construction of the original P01 theorem.
-/

namespace CF.P01

/-- Sum of all other arccos angles, excluding coordinate j. -/
noncomputable def otherAngleSum {d : ℕ}
    (r : Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑ i ∈ (Finset.univ.erase j), Real.arccos (r i)

/-- A single-coordinate update changes the total angle by replacing
    only the selected arccos term. -/
theorem angleSum_replaceCoordinate {d : ℕ}
    (r : Fin d → ℝ) (j : Fin d) (c : ℝ) :
    (∑ i : Fin d, Real.arccos (replaceCoordinate r j c i)) =
      otherAngleSum r j + Real.arccos c := by
  classical
  have hErase :
      (∑ i ∈ (Finset.univ.erase j),
        Real.arccos (replaceCoordinate r j c i)) =
      otherAngleSum r j := by
    unfold otherAngleSum
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [replaceCoordinate, hne]
  calc
    (∑ i : Fin d, Real.arccos (replaceCoordinate r j c i)) =
        (∑ i ∈ (Finset.univ.erase j),
          Real.arccos (replaceCoordinate r j c i)) +
          Real.arccos (replaceCoordinate r j c j) := by
        exact (Finset.sum_erase_add Finset.univ
          (fun i : Fin d => Real.arccos (replaceCoordinate r j c i))
          (Finset.mem_univ j)).symm
    _ = otherAngleSum r j + Real.arccos c := by
      rw [hErase]
      simp [replaceCoordinate]

/-- The total angle of the original vector is its other-angle sum
    plus the selected coordinate's angle. -/
theorem angleSum_otherAngleSum {d : ℕ}
    (r : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, Real.arccos (r i)) =
      otherAngleSum r j + Real.arccos (r j) := by
  have hSame : replaceCoordinate r j (r j) = r := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [replaceCoordinate]
    · simp [replaceCoordinate, hi]
  simpa only [hSame] using
    angleSum_replaceCoordinate r j (r j)

/-- Full geometric recursive step for an arbitrary saturated vector:
    the lower endpoint is saturated and has smaller fractional rank;
    the upper endpoint either has smaller rank or lies on the
    terminal total-angle-pi boundary. -/
theorem saturated_vector_fractional_split
    {d : ℕ} (r : Fin d → ℝ) (j : Fin d)
    (hj0 : 0 < r j) (hj1 : r j < 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    ∃ c w : ℝ,
      0 < c ∧ c ≤ 1 ∧
      0 ≤ w ∧ w ≤ 1 ∧
      (r = fun i => w * replaceCoordinate r j c i +
        (1 - w) * replaceCoordinate r j 0 i) ∧
      Real.pi ≤ (∑ i : Fin d,
        Real.arccos (replaceCoordinate r j 0 i)) ∧
      (fractionalCoordinates (replaceCoordinate r j 0)).card <
        (fractionalCoordinates r).card ∧
      Real.pi ≤ (∑ i : Fin d,
        Real.arccos (replaceCoordinate r j c i)) ∧
      ((c = 1 ∧
        (fractionalCoordinates (replaceCoordinate r j c)).card <
          (fractionalCoordinates r).card) ∨
       ((∑ i : Fin d,
         Real.arccos (replaceCoordinate r j c i)) = Real.pi)) := by
  let B : ℝ := otherAngleSum r j
  have hB : Real.pi ≤ B + Real.arccos (r j) := by
    rw [← angleSum_otherAngleSum r j]
    exact hSat
  obtain ⟨c, w, hc0, hc1, hw0, hw1, hScalar, hZeroSat,
      hUpper⟩ := saturation_coordinate_split B (r j) hj0 hj1 hB
  refine ⟨c, w, hc0, hc1, hw0, hw1,
    coordinate_convex_decomposition r j c w hScalar, ?_, ?_, ?_, ?_⟩
  · rw [angleSum_replaceCoordinate]
    exact hZeroSat
  · exact fractional_rank_decreases_at_zero r j hj0 hj1
  · rcases hUpper with hface | hboundary
    · rw [angleSum_replaceCoordinate, hface.2, Real.arccos_one]
      simpa only [add_zero] using hface.1
    · rw [angleSum_replaceCoordinate, hboundary.2]
  · rcases hUpper with hface | hboundary
    · left
      refine ⟨hface.2, ?_⟩
      rw [hface.2]
      exact fractional_rank_decreases_at_one r j hj0 hj1
    · right
      rw [angleSum_replaceCoordinate]
      exact hboundary.2

end CF.P01

end

-- Source: CF/P01/SaturationFiniteMix.lean
section

/-!
# FORM P01 R63: finite convex mixing of saturated phase witnesses

A saturated extremizer can be encoded as a finite probability mixture
of deterministic unit-circle phase vectors with product constantly -1.
The encoding is exact real/complex algebra, not a numerical finite
search. This module shows closure of that class under every convex
mixture, allowing the recursive geometric splitting of R62 to
be translated into a probability coupling.

The conversion of such a weighted finite law to a Bochner integral
is a separate proof step.
-/

namespace CF.P01

/-- A finite atomic probability coupling with marginal means r,
    unit-modulus coordinates and constant product -1. -/
structure SaturatedFiniteWitness {d : ℕ} (r : Fin d → ℝ) where
  n : ℕ
  weight : Fin n → ℝ
  atom : Fin n → Fin d → ℂ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_sum : (∑ k : Fin n, weight k) = 1
  unit_norm : ∀ k i, ‖atom k i‖ = 1
  product_neg_one : ∀ k, (∏ i : Fin d, atom k i) = (-1 : ℂ)
  marginal : ∀ i, (∑ k : Fin n, (weight k : ℂ) * atom k i) = (r i : ℂ)

/-- Every convex combination of two saturated finite laws again
    has a saturated finite law. The atoms are appended and their
    weights multiplied by the natural convex coefficients. -/
noncomputable def SaturatedFiniteWitness.mix
    {d : ℕ} {r s : Fin d → ℝ}
    (A : SaturatedFiniteWitness r)
    (B : SaturatedFiniteWitness s)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    SaturatedFiniteWitness (fun i => w * r i + (1 - w) * s i) := by
  let p : Fin (A.n + B.n) → ℝ :=
    Fin.append (fun k => w * A.weight k)
      (fun k => (1 - w) * B.weight k)
  let z : Fin (A.n + B.n) → Fin d → ℂ :=
    Fin.append A.atom B.atom
  refine {
    n := A.n + B.n,
    weight := p,
    atom := z,
    weight_nonneg := ?_,
    weight_sum := ?_,
    unit_norm := ?_,
    product_neg_one := ?_,
    marginal := ?_
  }
  · intro k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · change 0 ≤ p (Fin.castAdd B.n a)
      simp only [p, Fin.append_left]
      exact mul_nonneg hw0 (A.weight_nonneg a)
    · change 0 ≤ p (Fin.natAdd A.n b)
      simp only [p, Fin.append_right]
      exact mul_nonneg (sub_nonneg.mpr hw1) (B.weight_nonneg b)
  · change (∑ k : Fin (A.n + B.n), p k) = 1
    simp only [Fin.sum_univ_add, p, Fin.append_left,
      Fin.append_right, ← Finset.mul_sum]
    rw [A.weight_sum, B.weight_sum]
    ring
  · intro k i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · change ‖z (Fin.castAdd B.n a) i‖ = 1
      simpa only [z, Fin.append_left] using A.unit_norm a i
    · change ‖z (Fin.natAdd A.n b) i‖ = 1
      simpa only [z, Fin.append_right] using B.unit_norm b i
  · intro k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · change (∏ i : Fin d, z (Fin.castAdd B.n a) i) = -1
      simpa only [z, Fin.append_left] using A.product_neg_one a
    · change (∏ i : Fin d, z (Fin.natAdd A.n b) i) = -1
      simpa only [z, Fin.append_right] using B.product_neg_one b
  · intro i
    change (∑ k : Fin (A.n + B.n),
      (p k : ℂ) * z k i) =
        ((w * r i + (1 - w) * s i : ℝ) : ℂ)
    rw [Fin.sum_univ_add]
    simp only [p, z, Fin.append_left, Fin.append_right]
    have hA :
        (∑ k : Fin A.n, ((w * A.weight k : ℝ) : ℂ) * A.atom k i) =
          (w : ℂ) * (r i : ℂ) := by
      calc
        (∑ k : Fin A.n, ((w * A.weight k : ℝ) : ℂ) * A.atom k i) =
            (w : ℂ) *
              (∑ k : Fin A.n, (A.weight k : ℂ) * A.atom k i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          push_cast
          ring
        _ = (w : ℂ) * (r i : ℂ) := by rw [A.marginal i]
    have hB :
        (∑ k : Fin B.n,
            (((1 - w) * B.weight k : ℝ) : ℂ) * B.atom k i) =
          ((1 - w : ℝ) : ℂ) * (s i : ℂ) := by
      calc
        (∑ k : Fin B.n,
            (((1 - w) * B.weight k : ℝ) : ℂ) * B.atom k i) =
            ((1 - w : ℝ) : ℂ) *
              (∑ k : Fin B.n, (B.weight k : ℂ) * B.atom k i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          push_cast
          ring
        _ = ((1 - w : ℝ) : ℂ) * (s i : ℂ) := by
          rw [B.marginal i]
    rw [hA, hB]
    push_cast
    ring

end CF.P01

end

-- Source: CF/P01/SaturationStructural.lean
section

/-!
# FORM P01 R64: structural sufficiency by well-founded saturation splitting

The P01 source states that angle-boundary points and saturated cube
vertices generate the entire saturated domain by convex splitting.
This module proves the general structural result for ANY predicate
Good on real mean vectors satisfying three intrinsic conditions:

(1) Good holds at every saturated cube vertex (fractional rank zero).
(2) Good holds at the angle-sum-pi boundary.
(3) Good is closed under real convex combinations.

Then Good holds at EVERY saturated vector in [0,1]^d.

The proof is a strong induction on the number of fractional
coordinates, using the exact vector splitting theorem R62. This is a
standalone analytic general principle, not a finite enumeration.
To conclude the full original P01 source theorem, the witness
predicate still needs to be linked to the R56/R60 base laws and
the R63 finite-mixture operation.
-/

namespace CF.P01

/-- Any convexly stable property containing every admissible cube
    vertex and every angle-sum-pi point holds throughout the
    saturated region. The proof is genuinely well-founded. -/
theorem saturated_convex_generation
    {d : ℕ} (Good : (Fin d → ℝ) → Prop)
    (hCube : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) →
      (fractionalCoordinates r).card = 0 → Good r)
    (hBoundary : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      (∑ i : Fin d, Real.arccos (r i)) = Real.pi → Good r)
    (hConvex : ∀ (a b : Fin d → ℝ) (w : ℝ),
      0 ≤ w → w ≤ 1 → Good a → Good b →
      Good (fun i => w * a i + (1 - w) * b i))
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    Good r := by
  classical
  have hMain : ∀ n : ℕ, ∀ v : Fin d → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      Real.pi ≤ (∑ i : Fin d, Real.arccos (v i)) →
      (fractionalCoordinates v).card = n →
      Good v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro v hv hvsat hRank
        by_cases hEq : (∑ i : Fin d, Real.arccos (v i)) = Real.pi
        · exact hBoundary v hv hEq
        by_cases hn : n = 0
        · exact hCube v hv hvsat (hRank.trans hn)
        have hNonempty : (fractionalCoordinates v).Nonempty :=
          Finset.card_pos.mp (by rw [hRank]; exact Nat.pos_of_ne_zero hn)
        obtain ⟨j, hj⟩ := hNonempty
        have hjFractional : 0 < v j ∧ v j < 1 := by
          simpa only [fractionalCoordinates, Finset.mem_filter,
            Finset.mem_univ, true_and] using hj
        have hj0 : 0 < v j := hjFractional.1
        have hj1 : v j < 1 := hjFractional.2
        obtain ⟨c, w, hc0, hc1, hw0, hw1, hSplit,
          hSat0, hRank0, hSatC, hCase⟩ :=
          saturated_vector_fractional_split v j hj0 hj1 hvsat
        let v0 : Fin d → ℝ := replaceCoordinate v j 0
        let vc : Fin d → ℝ := replaceCoordinate v j c
        have hBound0 : ∀ i, 0 ≤ v0 i ∧ v0 i ≤ 1 := by
          intro i
          by_cases hi : i = j
          · subst i
            simp [v0, replaceCoordinate]
          · simpa [v0, replaceCoordinate, hi] using hv i
        have hBoundC : ∀ i, 0 ≤ vc i ∧ vc i ≤ 1 := by
          intro i
          by_cases hi : i = j
          · subst i
            simpa [vc, replaceCoordinate] using
              (show 0 ≤ c ∧ c ≤ 1 from ⟨hc0.le, hc1⟩)
          · simpa [vc, replaceCoordinate, hi] using hv i
        have hRank0lt : (fractionalCoordinates v0).card < n := by
          simpa only [v0, hRank] using hRank0
        have hGood0 : Good v0 :=
          ih (fractionalCoordinates v0).card hRank0lt
            v0 hBound0 hSat0 rfl
        have hGoodC : Good vc := by
          rcases hCase with ⟨hface, hRankC⟩ | hOnBoundary
          · have hRankClt : (fractionalCoordinates vc).card < n := by
              simpa only [vc, hRank] using hRankC
            exact ih (fractionalCoordinates vc).card hRankClt
              vc hBoundC hSatC rfl
          · exact hBoundary vc hBoundC hOnBoundary
        have hMix : Good (fun i => w * vc i + (1 - w) * v0 i) :=
          hConvex vc v0 w hw0 hw1 hGoodC hGood0
        change v = (fun i => w * vc i + (1 - w) * v0 i) at hSplit
        rw [hSplit]
        exact hMix
  exact hMain (fractionalCoordinates r).card r hr hSat rfl

end CF.P01

end

-- Source: CF/P01/SaturationFiniteBoundary.lean
section

/-!
# FORM P01 R65: finite atomic encoding of the angle-pi boundary law

At a prescribed phase vector with total angle exactly pi, the two
common-sign atoms already proved in R56 can be encoded directly
as a two-atom saturated finite witness. This is the base case
needed to apply R64's structural sufficiency theorem to the
finite-convex-law predicate. No approximation or search is used.
-/

namespace CF.P01

/-- The two common-sign phase configurations, indexed by Fin 2. -/
noncomputable def boundaryAtom {d : ℕ}
    (θ : Fin d → ℝ) (k : Fin 2) (i : Fin d) : ℂ :=
  if k = 0 then angularPhase (θ i) else angularPhase (-θ i)

/-- Every coordinate of either boundary atom is a unit complex phase. -/
theorem boundaryAtom_norm_one {d : ℕ}
    (θ : Fin d → ℝ) (k : Fin 2) (i : Fin d) :
    ‖boundaryAtom θ k i‖ = 1 := by
  unfold boundaryAtom
  split_ifs <;> simp [angularPhase, Complex.norm_exp]

/-- At total angle pi, both atoms have product -1 pointwise. -/
theorem boundaryAtom_product_neg_one {d : ℕ}
    (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi)
    (k : Fin 2) :
    (∏ i : Fin d, boundaryAtom θ k i) = (-1 : ℂ) := by
  by_cases hk : k = 0
  · simp only [boundaryAtom, if_pos hk]
    rw [angularPhase_prod, hSum]
    exact angularPhase_pi
  · simp only [boundaryAtom, if_neg hk]
    rw [angularPhase_prod, Finset.sum_neg_distrib, hSum]
    exact angularPhase_neg_pi

/-- Two equal positive weights give total mass one. -/
theorem boundaryWeights_sum :
    (∑ k : Fin 2, (1 / 2 : ℝ)) = 1 := by
  norm_num [Fin.sum_univ_two]

/-- Every normalized angle-sum-pi vector has an explicit finite
    two-atom saturated law with the correct cosine means. -/
noncomputable def boundaryFiniteWitness {d : ℕ}
    (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi) :
    SaturatedFiniteWitness (fun i => Real.cos (θ i)) := by
  refine {
    n := 2,
    weight := fun _ => (1 / 2 : ℝ),
    atom := boundaryAtom θ,
    weight_nonneg := ?_,
    weight_sum := ?_,
    unit_norm := ?_,
    product_neg_one := ?_,
    marginal := ?_
  }
  · intro k
    norm_num
  · exact boundaryWeights_sum
  · intro k i
    exact boundaryAtom_norm_one θ k i
  · intro k
    exact boundaryAtom_product_neg_one θ hSum k
  · intro i
    simp only [Fin.sum_univ_two]
    change
      (((1 / 2 : ℝ) : ℂ) * boundaryAtom θ 0 i +
        ((1 / 2 : ℝ) : ℂ) * boundaryAtom θ 1 i) =
        (Real.cos (θ i) : ℂ)
    have h0 : boundaryAtom θ 0 i = angularPhase (θ i) := by
      simp [boundaryAtom]
    have h1 : boundaryAtom θ 1 i = angularPhase (-(θ i)) := by
      simp [boundaryAtom]
    rw [h0, h1]
    calc
      (((1 / 2 : ℝ) : ℂ) * angularPhase (θ i) +
        ((1 / 2 : ℝ) : ℂ) * angularPhase (-(θ i))) =
          (angularPhase (θ i) + angularPhase (-(θ i))) / 2 := by
        push_cast
        ring
      _ = (Real.cos (θ i) : ℂ) :=
        angularPhase_average (θ i)

end CF.P01

end

-- Source: CF/P01/SaturationFiniteReduction.lean
section

/-!
# FORM P01 R66: the saturation theorem reduced to finite cube vertices

The finite-witness predicate is closed under every convex mixture by
R63, and includes the entire angle-sum-pi boundary by R65.
The generic strong-induction theorem R64 therefore shows that a
single remaining base lemma for saturated 0/1 cube vertices suffices
for the entire saturated domain. This is the explicit, reusable
structural reduction needed to join R60's parity construction.

The cube-vertex base is kept as a hypothesis here. No assertion
of the full source theorem is made until it is discharged and the
finite witness is realized by an actual probability measure.
-/

namespace CF.P01

/-- All normalized saturated boundary vectors have exact
    finite atomic phase witnesses. -/
theorem saturatedFinite_boundary
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hBoundary : (∑ i : Fin d, Real.arccos (r i)) = Real.pi) :
    Nonempty (SaturatedFiniteWitness r) := by
  let θ : Fin d → ℝ := fun i => Real.arccos (r i)
  have hCos : (fun i : Fin d => Real.cos (θ i)) = r := by
    funext i
    dsimp [θ]
    exact Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  rw [← hCos]
  exact ⟨boundaryFiniteWitness θ hBoundary⟩

/-- Finite saturated laws are stable under real convex mixing. -/
theorem saturatedFinite_convex
    {d : ℕ} (r s : Fin d → ℝ) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hr : Nonempty (SaturatedFiniteWitness r))
    (hs : Nonempty (SaturatedFiniteWitness s)) :
    Nonempty (SaturatedFiniteWitness
      (fun i => w * r i + (1 - w) * s i)) := by
  obtain ⟨A⟩ := hr
  obtain ⟨B⟩ := hs
  exact ⟨A.mix B w hw0 hw1⟩

/-- All saturated finite-witness existence reduces exactly to
    the cube-vertex base. The full geometric induction and
    mixture closure are incorporated, not postulated. -/
theorem saturatedFinite_of_cube_vertices
    {d : ℕ} (r : Fin d → ℝ)
    (hCube : ∀ v : Fin d → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      Real.pi ≤ (∑ i : Fin d, Real.arccos (v i)) →
      (fractionalCoordinates v).card = 0 →
      Nonempty (SaturatedFiniteWitness v))
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    Nonempty (SaturatedFiniteWitness r) := by
  exact saturated_convex_generation
    (Good := fun v => Nonempty (SaturatedFiniteWitness v))
    hCube saturatedFinite_boundary
    (fun a b w hw0 hw1 ha hb =>
      saturatedFinite_convex a b w hw0 hw1 ha hb)
    r hr hSat

end CF.P01

end

-- Source: CF/P01/SaturationFiniteExtraction.lean
section

/-!
# FORM P01 R69: convert a finite probability coupling to finite atoms

A genuine probability distribution on a finite measurable space can be
enumerated as finitely many atoms. Their weights are probabilities of
singletons. The exact Bochner-integral formula for finite spaces
transfers its complex marginal means to weighted complex sums.

No uniformity or independence is required; this construction can be
applied to the parity product-space witness from P01 R60.
-/

namespace CF.P01

open MeasureTheory

/-- Any finite probability coupling with unit phases, constant product
    minus one and prescribed real marginal means yields a finite atomic
    witness in the sense of P01 R63. -/
noncomputable def finiteSaturatedWitnessOfProbability
    {d : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Fin d → ℝ) (W : Fin d → Ω → ℂ)
    (hUnit : ∀ i a, ‖W i a‖ = 1)
    (hProduct : ∀ a, (∏ i : Fin d, W i a) = (-1 : ℂ))
    (hMeans : ∀ i, (∫ a, W i a ∂μ) = (r i : ℂ)) :
    SaturatedFiniteWitness r := by
  classical
  let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let p : Fin (Fintype.card Ω) → ℝ :=
    fun k => μ.real {e k}
  let z : Fin (Fintype.card Ω) → Fin d → ℂ :=
    fun k i => W i (e k)
  have hInt (i : Fin d) : Integrable (W i) μ := by
    have hMeas : Measurable (W i) := measurable_of_finite _
    refine Integrable.of_bound hMeas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun a => le_of_eq (hUnit i a)
  have hMass : (∑ a : Ω, μ.real {a}) = 1 := by
    have hOne : (∫ _a : Ω, (1 : ℝ) ∂μ) =
        ∑ a : Ω, μ.real {a} • (1 : ℝ) :=
      integral_fintype (integrable_const (1 : ℝ))
    have hValue : (∫ _a : Ω, (1 : ℝ) ∂μ) = 1 := by simp
    rw [hValue] at hOne
    simpa only [smul_eq_mul, mul_one] using hOne.symm
  have hFormula (i : Fin d) :
      (∫ a, W i a ∂μ) =
      ∑ a : Ω, ((μ.real {a} : ℝ) : ℂ) * W i a := by
    rw [integral_fintype (hInt i)]
    simp only [Complex.real_smul]
  refine {
    n := Fintype.card Ω,
    weight := p,
    atom := z,
    weight_nonneg := ?_,
    weight_sum := ?_,
    unit_norm := ?_,
    product_neg_one := ?_,
    marginal := ?_
  }
  · intro k
    change 0 ≤ μ.real {e k}
    exact measureReal_nonneg
  · change (∑ k : Fin (Fintype.card Ω), μ.real {e k}) = 1
    calc
      (∑ k : Fin (Fintype.card Ω), μ.real {e k}) =
          (∑ a : Ω, μ.real {a}) := by
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 1 := hMass
  · intro k i
    exact hUnit i (e k)
  · intro k
    exact hProduct (e k)
  · intro i
    change (∑ k : Fin (Fintype.card Ω),
      ((μ.real {e k} : ℝ) : ℂ) * W i (e k)) = (r i : ℂ)
    calc
      (∑ k : Fin (Fintype.card Ω),
        ((μ.real {e k} : ℝ) : ℂ) * W i (e k)) =
          (∑ a : Ω, ((μ.real {a} : ℝ) : ℂ) * W i a) := by
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = (∫ a, W i a ∂μ) := (hFormula i).symm
      _ = (r i : ℂ) := hMeans i

end CF.P01

end

-- Source: CF/P01/SaturationFiniteCube.lean
section

/-!
# P01 R70: finite atomic parity witness at a cube vertex

The original P01 saturation argument starts from cube vertices having
at least two zero marginal means. R60 already produced a genuine
probability law with the required means, unit phases and product -1.
R69 identifies the law with a finite weighted atomic witness.

This module closes the exact conversion for every specified zero
coordinate set containing two distinct indices. No product-measure
independence is assumed of the OUTPUT complex coordinates, and no
finite-state search or numerical certificate appears.
-/

namespace CF.P01

open MeasureTheory

/-- Every 0/1 mean vector with at least two distinct zero coordinates
    has a finite atomic saturated unit-phase witness. -/
noncomputable def saturatedCubeFiniteWitness
    {d : ℕ} (zero : Fin d → Prop) [DecidablePred zero]
    (i0 i1 : Fin d) (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) :
    SaturatedFiniteWitness
      (fun i : Fin d => if zero i then (0 : ℝ) else 1) := by
  classical
  let Ω := {i : Fin d // zero i} → Bool
  let μ : Measure Ω := parityProbability (ι := {i : Fin d // zero i})
  haveI : IsProbabilityMeasure fairCoin := by
    unfold fairCoin
    infer_instance
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ]
    unfold parityProbability
    infer_instance
  let W : Fin d → Ω → ℂ :=
    fun i b => cubeVertexCoupling zero i0 hi0 b i
  have hUnit : ∀ (i : Fin d) (b : Ω), ‖W i b‖ = 1 := by
    intro i b
    exact cubeVertexCoupling_norm_one zero i0 hi0 b i
  have hProduct : ∀ b : Ω, (∏ i : Fin d, W i b) = (-1 : ℂ) := by
    intro b
    exact cubeVertexCoupling_product_neg_one zero i0 hi0 b
  have hMean : ∀ i : Fin d,
      (∫ b, W i b ∂μ) =
        (((if zero i then (0 : ℝ) else 1) : ℝ) : ℂ) := by
    intro i
    change (∫ b : Ω, cubeVertexCoupling zero i0 hi0 b i
      ∂parityProbability) = _
    rw [cubeVertexCoupling_marginal zero i0 i1 hi0 hi1 hne i]
    split_ifs <;> norm_num
  exact finiteSaturatedWitnessOfProbability μ
    (fun i : Fin d => if zero i then (0 : ℝ) else 1)
    W hUnit hProduct hMean

/-- The exact cube-vertex existence statement consumed by the
    geometric saturation recursion once two zero indices are known. -/
theorem saturatedCubeFinite_of_two_zero_indices
    {d : ℕ} (zero : Fin d → Prop) [DecidablePred zero]
    (i0 i1 : Fin d) (hi0 : zero i0) (hi1 : zero i1)
    (hne : i1 ≠ i0) :
    Nonempty (SaturatedFiniteWitness
      (fun i : Fin d => if zero i then (0 : ℝ) else 1)) :=
  ⟨saturatedCubeFiniteWitness zero i0 i1 hi0 hi1 hne⟩

end CF.P01

end

-- Source: CF/P01/SaturationFiniteAll.lean
section

/-!
# P01 R71: saturated cube vertices contain two zero means

If every prescribed marginal mean belongs to {0,1}, the sum of the
arccos angles is (pi/2) times the number of zero coordinates.
Consequently total angle >= pi forces at least two zero means.
The parity finite witness of R70 then applies, and the well-founded
convex generation of R64 produces an atomic witness for every
saturated prescribed mean vector.

The final realization of a general weighted atomic witness as a
genuine probability measure is a separate analytic step.
-/

namespace CF.P01

/-- A mean vector in [0,1]^d with no fractional coordinates has
    only zero and one coordinates. -/
theorem zero_or_one_of_fractional_rank_zero
    {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hRank : (fractionalCoordinates v).card = 0) :
    ∀ i : Fin d, v i = 0 ∨ v i = 1 := by
  classical
  have hEmpty : fractionalCoordinates v = ∅ :=
    Finset.card_eq_zero.mp hRank
  intro i
  by_cases hi : v i = 0
  · exact Or.inl hi
  · right
    have hPos : 0 < v i := lt_of_le_of_ne (hv i).1 (Ne.symm hi)
    have hNot : ¬ v i < 1 := by
      intro hLt
      have hMem : i ∈ fractionalCoordinates v :=
        fractionalCoordinates_mem v i hPos hLt
      rw [hEmpty] at hMem
      simpa using hMem
    exact le_antisymm (hv i).2 (le_of_not_gt hNot)

/-- The source angle sum on a binary mean vector counts zero
    coordinates, with exact natural coefficient pi/2. -/
theorem binary_mean_angle_sum
    {d : ℕ} (v : Fin d → ℝ)
    (hBinary : ∀ i : Fin d, v i = 0 ∨ v i = 1) :
    (∑ i : Fin d, Real.arccos (v i)) =
      ((Finset.univ.filter (fun i : Fin d => v i = 0)).card : ℝ) *
        (Real.pi / 2) := by
  classical
  calc
    (∑ i : Fin d, Real.arccos (v i)) =
        ∑ i : Fin d,
          if v i = 0 then Real.pi / 2 else (0 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases hBinary i with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = ((Finset.univ.filter (fun i : Fin d => v i = 0)).card : ℝ) *
          (Real.pi / 2) := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]

/-- At saturation there must be at least two zero coordinates.
    This is a consequence of geometry, not an extra assumption. -/
theorem saturated_binary_has_two_zeros
    {d : ℕ} (v : Fin d → ℝ)
    (hBinary : ∀ i : Fin d, v i = 0 ∨ v i = 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (v i))) :
    ∃ i0 i1 : Fin d, v i0 = 0 ∧ v i1 = 0 ∧ i1 ≠ i0 := by
  classical
  let z : Finset (Fin d) :=
    Finset.univ.filter (fun i : Fin d => v i = 0)
  have hSum :
      (∑ i : Fin d, Real.arccos (v i)) =
        (z.card : ℝ) * (Real.pi / 2) := by
    exact binary_mean_angle_sum v hBinary
  have hCard : 1 < z.card := by
    by_contra hn
    have hCardLe : z.card ≤ 1 := by omega
    have hCardReal : (z.card : ℝ) ≤ 1 := by exact_mod_cast hCardLe
    rw [hSum] at hSat
    nlinarith [Real.pi_pos]
  obtain ⟨i0, hz0, i1, hz1, hne⟩ :=
    Finset.one_lt_card.mp hCard
  have hi0 : v i0 = 0 := by
    simpa only [z, Finset.mem_filter, Finset.mem_univ, true_and]
      using hz0
  have hi1 : v i1 = 0 := by
    simpa only [z, Finset.mem_filter, Finset.mem_univ, true_and]
      using hz1
  exact ⟨i0, i1, hi0, hi1, hne.symm⟩

/-- The cube-vertex assumption in the saturation recursion is
    fully discharged from the actual parity finite law. -/
theorem saturatedFinite_cube_vertex
    {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (v i)))
    (hRank : (fractionalCoordinates v).card = 0) :
    Nonempty (SaturatedFiniteWitness v) := by
  classical
  have hBinary := zero_or_one_of_fractional_rank_zero v hv hRank
  obtain ⟨i0, i1, h0, h1, hne⟩ :=
    saturated_binary_has_two_zeros v hBinary hSat
  have hvEq : (fun i : Fin d =>
      if v i = 0 then (0 : ℝ) else 1) = v := by
    funext i
    rcases hBinary i with hi0 | hi1
    · simp [hi0]
    · simp [hi1]
  rw [← hvEq]
  exact saturatedCubeFinite_of_two_zero_indices
    (fun i : Fin d => v i = 0) i0 i1 h0 h1 hne

/-- Main analytic saturation result at the finite atomic level:
    every saturated prescribed mean vector has a witness. -/
theorem saturatedFinite_all_means
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    Nonempty (SaturatedFiniteWitness r) := by
  apply saturatedFinite_of_cube_vertices r ?_ hr hSat
  intro v hv hVSat hRank
  exact saturatedFinite_cube_vertex v hv hVSat hRank

end CF.P01

end

-- Source: CF/P01/SaturationFiniteProbability.lean
section

/-!
# P01 R72: realization of every finite saturated witness as a measure

The output of the geometric saturation recursion is a finite weighted
atomic witness. This module constructs its associated probability mass
function, transports it to a genuine probability measure on Fin n,
and shows exact agreement of complex marginal integrals.

The coefficients and atoms remain arbitrary: the argument is an exact
finite probability law construction, not a discrete numerical search.
-/

namespace CF.P01

open MeasureTheory

/-- Nonnegative finite weights summing to one give a genuine PMF. -/
noncomputable def SaturatedFiniteWitness.pmf
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    PMF (Fin A.n) := by
  have hSum :
      (∑ k : Fin A.n, ENNReal.ofReal (A.weight k)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => A.weight_nonneg k)]
    rw [A.weight_sum]
    norm_num
  exact PMF.ofFintype (fun k => ENNReal.ofReal (A.weight k)) hSum

/-- The probability distribution on the finite atom index type. -/
noncomputable def SaturatedFiniteWitness.probabilityMeasure
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    Measure (Fin A.n) :=
  A.pmf.toMeasure

/-- The total measure is exactly one. -/
theorem SaturatedFiniteWitness.probabilityMeasure_prob
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    IsProbabilityMeasure A.probabilityMeasure := by
  unfold SaturatedFiniteWitness.probabilityMeasure
  infer_instance

/-- Atomic masses, converted back to real coefficients, recover the
    original weights exactly. -/
theorem SaturatedFiniteWitness.pmf_toReal
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r)
    (k : Fin A.n) :
    (A.pmf k).toReal = A.weight k := by
  simp [SaturatedFiniteWitness.pmf,
    ENNReal.toReal_ofReal (A.weight_nonneg k)]

/-- The finite-witness real marginal means are exactly the
    Bochner integrals of the same atom coordinates. -/
theorem SaturatedFiniteWitness.probabilityMeasure_marginal
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r)
    (i : Fin d) :
    (∫ k, A.atom k i ∂A.probabilityMeasure) = (r i : ℂ) := by
  change (∫ k, A.atom k i ∂A.pmf.toMeasure) = (r i : ℂ)
  rw [PMF.integral_eq_sum]
  calc
    (∑ k : Fin A.n, (A.pmf k).toReal • A.atom k i) =
        (∑ k : Fin A.n, (A.weight k : ℂ) * A.atom k i) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [A.pmf_toReal k]
      exact Complex.real_smul
    _ = (r i : ℂ) := A.marginal i

/-- The joint product has the pointwise value -1, so its
    genuine probability expectation is also -1. -/
theorem SaturatedFiniteWitness.probabilityMeasure_joint
    {d : ℕ} {r : Fin d → ℝ} (A : SaturatedFiniteWitness r) :
    (∫ k, ∏ i : Fin d, A.atom k i ∂A.probabilityMeasure) =
      (-1 : ℂ) := by
  letI : IsProbabilityMeasure A.probabilityMeasure :=
    A.probabilityMeasure_prob
  have hFun :
      (fun k : Fin A.n => ∏ i : Fin d, A.atom k i) =
      (fun _ : Fin A.n => (-1 : ℂ)) := by
    funext k
    exact A.product_neg_one k
  rw [hFun]
  simp

end CF.P01

end

-- Source: CF/P01/SaturationProfileSharp.lean
section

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

end

-- Source: CF/P01/GlobalProfile.lean
section

/-!
# P01 R75: the global prescribed-mean profile in all finite dimensions

The original P01 theorem has two genuinely different attainment
models: one common fair sign when the total angle is at most pi,
and a finite atomic probability measure with product -1 in the
saturated region. The unified formula is R-cos(min(S,pi)).
Both upper bounds are universal over arbitrary dependent couplings.

This is the combined source theorem in universal-upper-bound and
attaining-witness form; source-equivalence review is still separate.
-/

namespace CF.P01

open MeasureTheory

/-- Exact P01 sharp profile as a function of the prescribed moduli. -/
noncomputable def prescribedMeanProfile {d : ℕ}
    (r : Fin d → ℝ) : ℝ :=
  (∏ i : Fin d, r i) -
    Real.cos (min (∑ i : Fin d, Real.arccos (r i)) Real.pi)

/-- The source formula in the region before angular saturation. -/
theorem prescribedMeanProfile_unsaturated {d : ℕ}
    (r : Fin d → ℝ)
    (hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    prescribedMeanProfile r =
      (∏ i : Fin d, r i) -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  simp only [prescribedMeanProfile, min_eq_left hS]

/-- The same source formula after saturation at total angle pi. -/
theorem prescribedMeanProfile_saturated {d : ℕ}
    (r : Fin d → ℝ)
    (hS : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    prescribedMeanProfile r = 1 + ∏ i : Fin d, r i := by
  simp only [prescribedMeanProfile, min_eq_right hS, Real.cos_pi]
  ring

/-- Uniform sharp upper bound in all finite dimensions, including
    arbitrary dependence, complex phases and both angle regimes. -/
theorem profile_global_prescribed_upper
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i) :
    ‖factorizationDefect μ Z‖ ≤ prescribedMeanProfile r := by
  by_cases hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi
  · rw [prescribedMeanProfile_unsaturated r hS]
    exact profile_unsaturated_prescribed_upper μ Z r hMeas hUnit hMean hS
  · have hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) :=
      le_of_not_ge hS
    have hBound := profile_saturated_triangle_bound μ Z hMeas hUnit
    have hProd :
        (∏ i : Fin d, ‖∫ ω, Z i ω ∂μ‖) =
          ∏ i : Fin d, r i := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hMean i
    rw [hProd] at hBound
    rw [prescribedMeanProfile_saturated r hSat]
    exact hBound

/-- Attainment may use either a fair Bernoulli coupling (below pi)
    or a finite atomic measure (at and above pi). -/
def ProfileAttainable {d : ℕ} (r : Fin d → ℝ) : Prop :=
  ((∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi ∧
    ∃ W : Fin d → Bool → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂fairCoin) = (r i : ℂ)) ∧
      ‖factorizationDefect fairCoin W‖ = prescribedMeanProfile r) ∨
  (Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) ∧
    ∃ n : ℕ, ∃ ν : Measure (Fin n), ∃ W : Fin d → Fin n → ℂ,
      IsProbabilityMeasure ν ∧
      (∀ i k, ‖W i k‖ = 1) ∧
      (∀ k, (∏ i : Fin d, W i k) = (-1 : ℂ)) ∧
      (∀ i, (∫ k, W i k ∂ν) = (r i : ℂ)) ∧
      ‖factorizationDefect ν W‖ = prescribedMeanProfile r)

/-- There is a genuine attaining probability coupling at every
    admissible prescribed vector, with no numerical construction. -/
theorem profile_global_prescribed_attainment
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ProfileAttainable r := by
  by_cases hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi
  · left
    refine ⟨hS, ?_⟩
    obtain ⟨W, hUnit, hMean, hDef⟩ :=
      profile_unsaturated_prescribed_witness r hr hS
    refine ⟨W, hUnit, hMean, ?_⟩
    rw [prescribedMeanProfile_unsaturated r hS]
    exact hDef
  · right
    have hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) :=
      le_of_not_ge hS
    refine ⟨hSat, ?_⟩
    obtain ⟨A⟩ := saturatedFinite_all_means r hr hSat
    refine ⟨A.n, A.probabilityMeasure, (fun i k => A.atom k i),
      A.probabilityMeasure_prob, ?_, ?_, ?_, ?_⟩
    · intro i k
      exact A.unit_norm k i
    · intro k
      exact A.product_neg_one k
    · intro i
      exact A.probabilityMeasure_marginal i
    · rw [prescribedMeanProfile_saturated r hSat]
      exact A.probabilityMeasure_defect_norm (fun i => (hr i).1)

/-- Source P01 prescribed-mean theorem: every admissible coupling
    satisfies the displayed exact universal upper bound, and
    at least one actual probability coupling attains it. -/
theorem profile_global_prescribed_sharp
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i) :
    (‖factorizationDefect μ Z‖ ≤ prescribedMeanProfile r) ∧
      ProfileAttainable r := by
  exact ⟨profile_global_prescribed_upper μ Z r hMeas hUnit hMean,
    profile_global_prescribed_attainment r hr⟩

end CF.P01

end

-- Source: CF/P01/ScalarQuartic.lean
section

/-!
# P01 R79 — exact quartic scalar profile, with natural coefficients

The P01 critical-polynomial corollary reports the sharp scalar
constant C_4 = 9/7. This file proves its trigonometric scalar
optimization analytically and identifies an attaining angle.
The universal comparison across unequal prescribed mean moduli is
a separate paper-level reduction and is not asserted here.

The key identity is
  9/7 - (-7*x^4 + 8*x^2 - 1) = (7*x^2-4)^2/7.
-/

namespace CF.P01

/-- The fourth-angle scalar profile expressed in a real cosine coordinate. -/
def quarticScalarGap (x : ℝ) : ℝ :=
  -7 * x ^ 4 + 8 * x ^ 2 - 1

/-- The quartic Chebyshev-type identity for every real angle. -/
theorem quartic_cosine_identity (θ : ℝ) :
    Real.cos θ ^ 4 - Real.cos (4 * θ) =
      quarticScalarGap (Real.cos θ) := by
  have h4 : Real.cos (4 * θ) =
      2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
    calc
      Real.cos (4 * θ) = Real.cos (2 * (2 * θ)) := by ring
      _ = 2 * Real.cos (2 * θ) ^ 2 - 1 :=
        Real.cos_two_mul (2 * θ)
      _ = 2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
        rw [Real.cos_two_mul θ]
  rw [h4]
  unfold quarticScalarGap
  ring

/-- Sharp global quartic scalar bound, with no restriction on x. -/
theorem quarticScalarGap_le (x : ℝ) :
    quarticScalarGap x ≤ 9 / 7 := by
  have hsq : 0 ≤ (7 * x ^ 2 - 4) ^ 2 := sq_nonneg _
  unfold quarticScalarGap
  nlinarith [hsq]

/-- Equality is attained at every x with x²=4/7. -/
theorem quarticScalarGap_eq_of_sq (x : ℝ)
    (hx : x ^ 2 = 4 / 7) :
    quarticScalarGap x = 9 / 7 := by
  unfold quarticScalarGap
  have hx4 : x ^ 4 = (4 / 7 : ℝ) ^ 2 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (4 / 7 : ℝ) ^ 2 := by rw [hx]
  rw [hx4, hx]
  norm_num

/-- The elementary profile formula has the exact sharp value 9/7
    at a concrete point in the unit interval. -/
theorem quarticScalarGap_attainment :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      quarticScalarGap x = 9 / 7 := by
  let x : ℝ := Real.sqrt (4 / 7)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 4 / 7 := Real.sq_sqrt (by norm_num)
  have hx1 : x ≤ 1 := by
    nlinarith [hx2]
  exact ⟨x, hx0, hx1, quarticScalarGap_eq_of_sq x hx2⟩

/-- All angles satisfy the sharp fourth-angle scalar upper bound. -/
theorem quartic_angle_bound (θ : ℝ) :
    Real.cos θ ^ 4 - Real.cos (4 * θ) ≤ 9 / 7 := by
  rw [quartic_cosine_identity]
  exact quarticScalarGap_le (Real.cos θ)

/-- The bound is attained by an angle in the first quadrant. -/
theorem quartic_angle_attainment :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      Real.cos θ ^ 4 - Real.cos (4 * θ) = 9 / 7 := by
  let c : ℝ := Real.sqrt (4 / 7)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 4 / 7 := Real.sq_sqrt (by norm_num)
  have hc1 : c ≤ 1 := by nlinarith [hc2]
  refine ⟨Real.arccos c, Real.arccos_nonneg _, ?_, ?_⟩
  · exact Real.arccos_le_pi_div_two.mpr hc0
  · rw [quartic_cosine_identity, Real.cos_arccos (by linarith) hc1]
    exact quarticScalarGap_eq_of_sq c hc2

end CF.P01

end

-- Source: CF/P01/ChebyshevFourthNorm.lean
section

/-!
# P01 R80: global absolute fourth Chebyshev deviation

The source P01 cor:critical claims C_4=9/7 for the whole Chebyshev
norm on [-1,1]. R79 already gave the sharp upper bound for
  x^4 - cos(4 arccos x).
Here we supply the opposite sign and the actual polynomial
uniform-norm statement, with an explicit equality witness.

Only exact polynomial inequalities and natural coefficients enter.
-/

namespace CF.P01

/-- The fourth Chebyshev polynomial, with integer coefficients. -/
def fourthChebyshev (x : ℝ) : ℝ :=
  8 * x ^ 4 - 8 * x ^ 2 + 1

/-- Exact fourth-polynomial factorization gap. -/
theorem fourthChebyshev_sub_power (x : ℝ) :
    fourthChebyshev x - x ^ 4 = -quarticScalarGap x := by
  unfold fourthChebyshev quarticScalarGap
  ring

/-- The lower gap estimate uses only |x| <= 1. -/
theorem quarticScalarGap_ge_of_abs_le_one
    (x : ℝ) (hx : |x| ≤ 1) :
    -1 ≤ quarticScalarGap x := by
  have hx1 : -1 ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ 1 := (abs_le.mp hx).2
  have hprod : 0 ≤ (1 - x) * (1 + x) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : x ^ 2 ≤ 1 := by nlinarith [hprod]
  have hnonneg : 0 ≤ x ^ 2 * (8 - 7 * x ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  unfold quarticScalarGap
  nlinarith [hnonneg]

/-- The R79 sharp upper bound also bounds absolute value
    on the complete source interval [-1,1]. -/
theorem quarticScalarGap_abs_le_of_abs_le_one
    (x : ℝ) (hx : |x| ≤ 1) :
    |quarticScalarGap x| ≤ 9 / 7 := by
  have hlow := quarticScalarGap_ge_of_abs_le_one x hx
  have hupp := quarticScalarGap_le x
  exact abs_le.mpr ⟨by linarith, hupp⟩

/-- The full fourth Chebyshev uniform bound, rather than just
    the positive side of the scalar profile. -/
theorem fourthChebyshev_deviation_le
    (x : ℝ) (hx : |x| ≤ 1) :
    |fourthChebyshev x - x ^ 4| ≤ 9 / 7 := by
  rw [fourthChebyshev_sub_power, abs_neg]
  exact quarticScalarGap_abs_le_of_abs_le_one x hx

/-- The sharp fourth Chebyshev norm is actually attained inside [0,1]. -/
theorem fourthChebyshev_deviation_attainment :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      |fourthChebyshev x - x ^ 4| = 9 / 7 := by
  obtain ⟨x, hx0, hx1, hgap⟩ := quarticScalarGap_attainment
  refine ⟨x, hx0, hx1, ?_⟩
  rw [fourthChebyshev_sub_power, abs_neg, hgap]
  norm_num

/-- The source C_4=9/7 claim as an elementary universal
    bound and an attaining witness, without choosing a sup type. -/
theorem fourthChebyshev_norm_sharp :
    (∀ x : ℝ, |x| ≤ 1 →
      |fourthChebyshev x - x ^ 4| ≤ 9 / 7) ∧
    (∃ x : ℝ, |x| ≤ 1 ∧
      |fourthChebyshev x - x ^ 4| = 9 / 7) := by
  constructor
  · exact fourthChebyshev_deviation_le
  · obtain ⟨x, hx0, hx1, heq⟩ :=
      fourthChebyshev_deviation_attainment
    refine ⟨x, ?_, heq⟩
    exact abs_le.mpr ⟨by linarith, hx1⟩

end CF.P01

end

-- Source: CF/P01/ChebyshevThirdNorm.lean
section

/-!
# P01 R81: exact third Chebyshev norm C_3 = 2/sqrt(3)

The source critical-polynomial corollary gives C_3=2/sqrt(3).
This proof uses the exact cubic factorization
  2 - 3*y + y^3 = (y-1)^2*(y+2), y=sqrt(3)*x.
No numerical root isolation, interval approximation, or certificate.
-/

namespace CF.P01

def cubicScalarGap (x : ℝ) : ℝ := 3 * x - 3 * x ^ 3

def thirdChebyshev (x : ℝ) : ℝ := 4 * x ^ 3 - 3 * x

theorem thirdChebyshev_sub_power (x : ℝ) :
    thirdChebyshev x - x ^ 3 = -cubicScalarGap x := by
  unfold thirdChebyshev cubicScalarGap
  ring

/-- The natural-coefficient factorization behind the sharp C_3. -/
theorem cubic_scalar_factor_identity (x : ℝ) :
    2 - Real.sqrt 3 * cubicScalarGap x =
      (Real.sqrt 3 * x - 1) ^ 2 * (Real.sqrt 3 * x + 2) := by
  have ha2 : (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  have ha3 : (Real.sqrt (3 : ℝ)) ^ 3 = 3 * Real.sqrt 3 := by
    calc
      (Real.sqrt (3 : ℝ)) ^ 3 =
          (Real.sqrt (3 : ℝ)) ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [ha2]
  have hpow :
      (Real.sqrt 3 * x) ^ 3 = 3 * Real.sqrt 3 * x ^ 3 := by
    rw [mul_pow, ha3]
  unfold cubicScalarGap
  calc
    2 - Real.sqrt 3 * (3 * x - 3 * x ^ 3) =
        2 - 3 * Real.sqrt 3 * x +
          (Real.sqrt 3 * x) ^ 3 := by rw [hpow]; ring
    _ = (Real.sqrt 3 * x - 1) ^ 2 *
          (Real.sqrt 3 * x + 2) := by ring

/-- The sharp global cubic scalar upper bound for x >= 0. -/
theorem cubicScalarGap_le (x : ℝ) (hx : 0 ≤ x) :
    cubicScalarGap x ≤ 2 / Real.sqrt 3 := by
  have ha : 0 < Real.sqrt (3 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  have hroot : 0 ≤ Real.sqrt (3 : ℝ) * x :=
    mul_nonneg ha.le hx
  have hfactor :
      0 ≤ (Real.sqrt 3 * x - 1) ^ 2 *
        (Real.sqrt 3 * x + 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hidentity := cubic_scalar_factor_identity x
  have hmul : Real.sqrt 3 * cubicScalarGap x ≤ 2 := by
    linarith
  have hmul' : cubicScalarGap x * Real.sqrt 3 ≤ 2 := by
    nlinarith [hmul]
  exact (le_div_iff₀ ha).2 hmul'

/-- On the unit interval the cubic gap is nonnegative. -/
theorem cubicScalarGap_nonneg_unit
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ cubicScalarGap x := by
  have hs : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hfactor : 0 ≤ x * (1 - x ^ 2) :=
    mul_nonneg hx0 (by linarith)
  unfold cubicScalarGap
  nlinarith [hfactor]

theorem cubicScalarGap_neg (x : ℝ) :
    cubicScalarGap (-x) = -cubicScalarGap x := by
  unfold cubicScalarGap
  ring

/-- Whole Chebyshev interval, not only first-quadrant angles. -/
theorem cubicScalarGap_abs_le
    (x : ℝ) (hx : |x| ≤ 1) :
    |cubicScalarGap x| ≤ 2 / Real.sqrt 3 := by
  rcases abs_le.mp hx with ⟨hxlo, hxhi⟩
  by_cases hx0 : 0 ≤ x
  · have hnonneg := cubicScalarGap_nonneg_unit x hx0 hxhi
    rw [abs_of_nonneg hnonneg]
    exact cubicScalarGap_le x hx0
  · have hy0 : 0 ≤ -x := by linarith
    have hy1 : -x ≤ 1 := by linarith
    have hnonneg := cubicScalarGap_nonneg_unit (-x) hy0 hy1
    have hupper := cubicScalarGap_le (-x) hy0
    rw [cubicScalarGap_neg] at hnonneg hupper
    rw [abs_of_nonpos (by linarith : cubicScalarGap x ≤ 0)]
    linarith

/-- Exact optimal value at x=1/sqrt(3). -/
theorem cubicScalarGap_attainment :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      cubicScalarGap x = 2 / Real.sqrt 3 := by
  let a : ℝ := Real.sqrt 3
  let x : ℝ := 1 / a
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.2 (by norm_num)
  have ha2 : a ^ 2 = 3 := by
    dsimp [a]
    exact Real.sq_sqrt (by norm_num)
  have ha1 : 1 ≤ a := by nlinarith [ha2]
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact (div_le_iff₀ ha).2 (by linarith)
  have hax : a * x = 1 := by
    dsimp [x]
    field_simp [ne_of_gt ha]
  have hfac := cubic_scalar_factor_identity x
  have hzero : 2 - a * cubicScalarGap x = 0 := by
    change 2 - a * cubicScalarGap x =
      (a * x - 1) ^ 2 * (a * x + 2) at hfac
    rw [hax] at hfac
    norm_num at hfac ⊢
    linarith
  have heq : cubicScalarGap x = 2 / a := by
    apply (eq_div_iff (ne_of_gt ha)).2
    nlinarith [hzero]
  exact ⟨x, hx0, hx1, heq⟩

/-- The third Chebyshev uniform absolute norm is exactly 2/sqrt(3). -/
theorem thirdChebyshev_norm_sharp :
    (∀ x : ℝ, |x| ≤ 1 →
      |thirdChebyshev x - x ^ 3| ≤ 2 / Real.sqrt 3) ∧
    (∃ x : ℝ, |x| ≤ 1 ∧
      |thirdChebyshev x - x ^ 3| = 2 / Real.sqrt 3) := by
  constructor
  · intro x hx
    rw [thirdChebyshev_sub_power, abs_neg]
    exact cubicScalarGap_abs_le x hx
  · obtain ⟨x, hx0, hx1, heq⟩ :=
      cubicScalarGap_attainment
    refine ⟨x, abs_le.mpr ⟨by linarith, hx1⟩, ?_⟩
    rw [thirdChebyshev_sub_power, abs_neg, heq]
    exact abs_of_nonneg (by positivity)

end CF.P01

end

-- Source: CF/P01/CosineJensen.lean
section

/-!
# FORM P01 R82 — uniform Jensen inequality for first-quadrant cosines

This is the second half of the proposed equal-angle reduction for
P01's universal constant. It applies to every finite dimension d>=1
and arbitrary nonnegative angles theta_i<=pi/2. Unlike a numerical
optimization certificate, the argument invokes strict concavity of
cosine and finite Jensen with exact rational-uniform weights.

Source: P01 cor:critical / thm:Cd, source SHA256
abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

/-- The d equal weights sum to one, also for d=1. -/
theorem uniform_cosine_weights_sum {d : ℕ} (hd : 0 < d) :
    (∑ _i : Fin d, (1 / (d : ℝ))) = 1 := by
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  calc
    (∑ _i : Fin d, (1 / (d : ℝ))) =
        (d : ℝ) * (1 / (d : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_one_div_cancel hn

/-- Finite Jensen for the strictly concave cosine on the first quadrant.
    Using uniform nonnegative weights is sufficient; no log cosine is used. -/
theorem cosine_uniform_jensen
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∑ i : Fin d, (1 / (d : ℝ)) * Real.cos (θ i)) ≤
      Real.cos (∑ i : Fin d, (1 / (d : ℝ)) * θ i) := by
  have hc : ConcaveOn ℝ
      (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) Real.cos :=
    strictConcaveOn_cos_Icc.concaveOn
  have hweights : (∑ i : Fin d, (1 / (d : ℝ))) = 1 :=
    uniform_cosine_weights_sum hd
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ (1 / (d : ℝ)) := by
    intro i hi
    positivity
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      θ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro i hi
    rcases hθ i with ⟨h0, h1⟩
    exact ⟨by linarith, h1⟩
  simpa only [smul_eq_mul] using
    (hc.le_map_sum (t := Finset.univ)
      (w := fun _ : Fin d => (1 / (d : ℝ)))
      (p := θ) hnonneg hweights hmem)

/-- Normalized form of the Jensen inequality, suitable for P01.
    The two denominators are the exact dimension d, not a fitted constant. -/
theorem cosine_uniform_mean_le
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) ≤
      Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) := by
  have hj := cosine_uniform_jensen hd θ hθ
  have hL :
      (∑ i : Fin d, (1 / (d : ℝ)) * Real.cos (θ i)) =
        (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  have hR :
      (∑ i : Fin d, (1 / (d : ℝ)) * θ i) =
        (∑ i : Fin d, θ i) / (d : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  rw [← hL, ← hR]
  exact hj

end CF.P01

end

-- Source: CF/P01/EqualAngleAMGM.lean
section

/-!
# FORM P01 R83 — finite AM-GM and cosine equal-angle majorization

For d>=1 and angles in [0, pi/2], the exact analytic inequality is
  prod cos(theta_i) <= cos((sum theta_i)/d)^d.

The proof is finite AM-GM with weights 1/d, followed by the
kernel-checked Jensen component. It does not assume a finite-support
coupling and does not use a computational optimization certificate.

This is the principal equal-angle reduction candidate for P01 thm:Cd.
-/

namespace CF.P01

/-- Equal-weight AM–GM, on an arbitrary nonnegative finite vector.
    The source dimension is kept explicit in the power. -/
theorem finite_uniform_amgm
    {d : ℕ} (hd : 0 < d)
    (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i : Fin d, z i) ≤
      ((∑ i : Fin d, z i) / (d : ℝ)) ^ d := by
  have hW : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ ((d : ℝ)⁻¹) := by
    intro i hi
    positivity
  have hZ : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ z i := by
    intro i hi
    exact hz i
  have hWeight : (∑ i : Fin d, ((d : ℝ)⁻¹)) = 1 := by
    simpa only [one_div] using uniform_cosine_weights_sum hd
  have hGM := Real.geom_mean_le_arith_mean_weighted
    (Finset.univ : Finset (Fin d))
    (fun _ : Fin d => ((d : ℝ)⁻¹)) z hW hWeight hZ
  have hProdPow :
      (∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹) =
        ∏ i : Fin d, z i ^ ((d : ℝ)⁻¹) := by
    exact (Real.finsetProd_rpow
      (Finset.univ : Finset (Fin d)) z hZ ((d : ℝ)⁻¹)).symm
  have hSum :
      (∑ i : Fin d, ((d : ℝ)⁻¹) * z i) =
        (∑ i : Fin d, z i) / (d : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  have hAM :
      (∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹) ≤
        (∑ i : Fin d, z i) / (d : ℝ) := by
    rw [hProdPow, ← hSum]
    exact hGM
  have hProdNonneg : 0 ≤ ∏ i : Fin d, z i :=
    Finset.prod_nonneg (fun i hi => hz i)
  have hPow :
      ((∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹)) ^ d ≤
        ((∑ i : Fin d, z i) / (d : ℝ)) ^ d :=
    pow_le_pow_left₀ (Real.rpow_nonneg hProdNonneg _) hAM d
  calc
    (∏ i : Fin d, z i) =
        ((∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹)) ^ d :=
      (Real.rpow_inv_natCast_pow hProdNonneg (Nat.ne_of_gt hd)).symm
    _ ≤ _ := hPow

/-- The equal-angle reduction, with precise coefficients 1/d and
    arbitrary nonnegative first-quadrant angles. -/
theorem cosine_equal_angle_majorization
    {d : ℕ} (hd : 0 < d)
    (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∏ i : Fin d, Real.cos (θ i)) ≤
      Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) ^ d := by
  have hCos : ∀ i, 0 ≤ Real.cos (θ i) := by
    intro i
    have hπ : 0 ≤ Real.pi / 2 := by positivity
    exact Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr hπ).trans (hθ i).1, (hθ i).2⟩
  have hGM := finite_uniform_amgm hd
    (fun i => Real.cos (θ i)) hCos
  have hJensen := cosine_uniform_mean_le hd θ hθ
  have hAvgNonneg :
      0 ≤ (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) := by
    exact div_nonneg
      (Finset.sum_nonneg fun i hi => hCos i)
      (Nat.cast_nonneg _)
  exact hGM.trans (pow_le_pow_left₀ hAvgNonneg hJensen d)

end CF.P01

end

-- Source: CF/P01/UniversalEqualAngle.lean
section

/-!
# FORM P01 R84 — universal prescribed-profile upper reduction

The already verified general P01 profile is
prod r_i - cos(min(sum arccos(r_i), pi)).
Finite AM-GM + cosine Jensen reduce the unrestricted mean vector
to equal angles without independence, numerical optimization, or
a log-cosine singularity at zero.

This file handles the unsaturated and saturated domains separately.
It does not claim the scalar maximizer has been identified.
-/

namespace CF.P01

/-- Every first-quadrant angle vector has a first-quadrant average. -/
theorem cosine_average_angle_in_first_quadrant
    {d : ℕ} (hd : 0 < d)
    (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    0 ≤ (∑ i : Fin d, θ i) / (d : ℝ) ∧
      (∑ i : Fin d, θ i) / (d : ℝ) ≤ Real.pi / 2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsum0 : 0 ≤ (∑ i : Fin d, θ i) :=
    Finset.sum_nonneg (fun i hi => (hθ i).1)
  have hsumhi : (∑ i : Fin d, θ i) ≤
      (d : ℝ) * (Real.pi / 2) := by
    calc
      (∑ i : Fin d, θ i) ≤
          (∑ _i : Fin d, Real.pi / 2) :=
            Finset.sum_le_sum (fun i hi => (hθ i).2)
      _ = (d : ℝ) * (Real.pi / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  constructor
  · exact div_nonneg hsum0 hdpos.le
  · exact (div_le_iff₀ hdpos).2 (by linarith)

/-- In the saturated domain sum theta >= pi, the product is bounded
    by the boundary equal-angle product cos(pi/d)^d. -/
theorem cosine_saturated_equal_angle_bound
    {d : ℕ} (hd : 2 ≤ d)
    (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2)
    (hS : Real.pi ≤ ∑ i : Fin d, θ i) :
    (∏ i : Fin d, Real.cos (θ i)) ≤
      Real.cos (Real.pi / (d : ℝ)) ^ d := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hAvgRange :=
    cosine_average_angle_in_first_quadrant hdposNat θ hθ
  have hPiAvg : Real.pi / (d : ℝ) ≤
      (∑ i : Fin d, θ i) / (d : ℝ) :=
    div_le_div_of_nonneg_right hS hdpos.le
  have hPiDiv0 : 0 ≤ Real.pi / (d : ℝ) :=
    div_nonneg Real.pi_pos.le hdpos.le
  have hAvgPi :
      (∑ i : Fin d, θ i) / (d : ℝ) ≤ Real.pi := by
    linarith [hAvgRange.2, Real.pi_pos]
  have hCosLe : Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) ≤
      Real.cos (Real.pi / (d : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hPiDiv0 hAvgPi hPiAvg
  have hCosNonneg :
      0 ≤ Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hAvgRange.1], hAvgRange.2⟩
  have hMajor := cosine_equal_angle_majorization hdposNat θ hθ
  exact hMajor.trans (pow_le_pow_left₀ hCosNonneg hCosLe d)

/-- The exact P01 profile, before saturation, is bounded by the
    scalar equal-angle profile at the average angle. -/
theorem prescribed_profile_unsaturated_equal_angle
    {d : ℕ} (hd : 0 < d)
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hS : (∑ i : Fin d, Real.arccos (r i)) ≤ Real.pi) :
    prescribedMeanProfile r ≤
      Real.cos ((∑ i : Fin d, Real.arccos (r i)) / (d : ℝ)) ^ d -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
  have hθ : ∀ i, 0 ≤ Real.arccos (r i) ∧
      Real.arccos (r i) ≤ Real.pi / 2 := by
    intro i
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (hr i).1⟩
  have hCos (i : Fin d) : Real.cos (Real.arccos (r i)) = r i :=
    Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  have hMaj := cosine_equal_angle_majorization hd
    (fun i => Real.arccos (r i)) hθ
  simp_rw [hCos] at hMaj
  rw [prescribedMeanProfile_unsaturated r hS]
  exact sub_le_sub_right hMaj _

/-- After saturation the source profile never exceeds the scalar
    equal-angle endpoint value 1+cos(pi/d)^d. -/
theorem prescribed_profile_saturated_equal_angle
    {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hS : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    prescribedMeanProfile r ≤
      1 + Real.cos (Real.pi / (d : ℝ)) ^ d := by
  have hθ : ∀ i, 0 ≤ Real.arccos (r i) ∧
      Real.arccos (r i) ≤ Real.pi / 2 := by
    intro i
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (hr i).1⟩
  have hCos (i : Fin d) : Real.cos (Real.arccos (r i)) = r i :=
    Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  have hMaj := cosine_saturated_equal_angle_bound hd
    (fun i => Real.arccos (r i)) hθ hS
  simp_rw [hCos] at hMaj
  rw [prescribedMeanProfile_saturated r hS]
  simpa only [add_comm] using add_le_add_left hMaj 1

end CF.P01

end

-- Source: CF/P01/ScalarProfileReduction.lean
section

/-!
# FORM P01 R85 — universal profile dominated by one equal angle

For every d>=2 and prescribed real mean moduli r_i in [0,1],
there is an angle alpha in [0,pi/d] for which the actual globally
verified profile is bounded by cos(alpha)^d-cos(d*alpha).

This folds the unsaturated and saturated cases into one scalar gate.
It is the analytic upper half of the source P01 universal C_d
reduction; a common-sign attaining scalar witness is a separate gate.
-/

namespace CF.P01

/-- Exact reduction to an equal angle: an existential finite-dimensional
    majorant without introducing a supremum over all probability spaces. -/
theorem prescribed_profile_dominated_by_scalar
    {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      prescribedMeanProfile r ≤
        Real.cos α ^ d - Real.cos ((d : ℝ) * α) := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  let S : ℝ := ∑ i : Fin d, Real.arccos (r i)
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun i hi => Real.arccos_nonneg _)
  by_cases hS : S ≤ Real.pi
  · let α : ℝ := S / (d : ℝ)
    refine ⟨α, ?_, ?_, ?_⟩
    · exact div_nonneg hSnonneg hdpos.le
    · exact div_le_div_of_nonneg_right hS hdpos.le
    · have hUnsat : prescribedMeanProfile r ≤
          Real.cos (S / (d : ℝ)) ^ d - Real.cos S :=
        prescribed_profile_unsaturated_equal_angle hdposNat r hr hS
      have hmul : (d : ℝ) * (S / (d : ℝ)) = S := by
        field_simp [ne_of_gt hdpos]
      simpa only [α, hmul] using hUnsat
  · have hSat : Real.pi ≤ S := le_of_not_ge hS
    refine ⟨Real.pi / (d : ℝ), ?_, le_rfl, ?_⟩
    · exact div_nonneg Real.pi_pos.le hdpos.le
    · have hBound : prescribedMeanProfile r ≤
          1 + Real.cos (Real.pi / (d : ℝ)) ^ d :=
        prescribed_profile_saturated_equal_angle hd r hr hSat
      have hmul : (d : ℝ) * (Real.pi / (d : ℝ)) = Real.pi := by
        field_simp [ne_of_gt hdpos]
      calc
        prescribedMeanProfile r ≤
            1 + Real.cos (Real.pi / (d : ℝ)) ^ d := hBound
        _ = Real.cos (Real.pi / (d : ℝ)) ^ d -
              Real.cos ((d : ℝ) * (Real.pi / (d : ℝ))) := by
            rw [hmul, Real.cos_pi]
            ring

end CF.P01

end

-- Source: CF/P01/ScalarReductionSharp.lean
section

/-!
# FORM P01 R86 — exact scalar reduction, including attainment

Together with the established global P01 prescribed profile, these
statements identify the universal d-dimensional optimization with
the single equal-angle family f_d(alpha)=cos(alpha)^d-cos(d*alpha)
on [0,pi/d]. The proof uses only AM-GM, Jensen, and the already
kernel-verified common fair-sign probability witness.

It does not claim uniqueness of the scalar maximizer, strict
growth of universal constants or whole-interval Chebyshev identity.
-/

namespace CF.P01

open MeasureTheory

/-- The fair-sign coupling realizes the scalar profile at every angle
    in the exact scalar optimization interval, for all d>=2. -/
theorem scalar_equal_angle_attained
    {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ)) :
    ∃ W : Fin d → Bool → ℂ,
      (∀ i b, ‖W i b‖ = 1) ∧
      (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
      ‖factorizationDefect fairCoin W‖ =
        Real.cos α ^ d - Real.cos ((d : ℝ) * α) := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hαhalf : α ≤ Real.pi / 2 := by
    have hp : Real.pi / (d : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hdpos).2
      calc
        Real.pi = (Real.pi / 2) * 2 := by ring
        _ ≤ (Real.pi / 2) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
    exact hαπ.trans hp
  have hCos0 : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα0], hαhalf⟩
  let θ : Fin d → ℝ := fun _ => α
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => hα0
  have hc : ∀ i, 0 ≤ Real.cos (θ i) := fun i => hCos0
  have hsum : (∑ i : Fin d, θ i) = (d : ℝ) * α := by
    simp [θ, Finset.sum_const, nsmul_eq_mul]
  have hsumle : (∑ i : Fin d, θ i) ≤ Real.pi := by
    rw [hsum]
    have hmul := (le_div_iff₀ hdpos).1 hαπ
    nlinarith
  refine ⟨(fun i b => angularCommonSign θ b i), ?_, ?_, ?_⟩
  · intro i b
    exact angularCommonSign_norm_one θ b i
  · intro i
    rw [fairCoin_angular_marginal]
  · have hAtt := common_sign_profile_attained θ hθ0 hc hsumle
    have hProd : (∏ i : Fin d, Real.cos (θ i)) =
        Real.cos α ^ d := by
      simp [θ]
    rw [hsum, hProd] at hAtt
    exact hAtt

/-- The exact equal-angle reduction as two complementary source-level
    statements: every prescribed profile is dominated by a scalar
    candidate, and every scalar candidate is realized probabilistically. -/
theorem universal_scalar_reduction_sharp
    {d : ℕ} (hd : 2 ≤ d) :
    (∀ r : Fin d → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
        prescribedMeanProfile r ≤
          Real.cos α ^ d - Real.cos ((d : ℝ) * α)) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / (d : ℝ) →
      ∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
        ‖factorizationDefect fairCoin W‖ =
          Real.cos α ^ d - Real.cos ((d : ℝ) * α)) := by
  constructor
  · intro r hr
    exact prescribed_profile_dominated_by_scalar hd r hr
  · intro α hα0 hαπ
    exact scalar_equal_angle_attained hd α hα0 hαπ

end CF.P01

end

-- Source: CF/P01/ScalarMaximum.lean
section

/-!
# FORM P01 R89 — an attained universal scalar maximum

The source optimization is realized by a continuous equal-angle function
on a compact real interval. Combining finite AM-GM, Jensen and the fair
sign model gives both an all-prescribed-profiles bound and its attainment.
No numerical optimizer, finite enumeration, or certificate is used.

Original P01 source SHA-256:
abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

open MeasureTheory

/-- The exact equal-angle scalar objective in integer dimension d. -/
noncomputable def scalarAngleValue (d : ℕ) (α : ℝ) : ℝ :=
  Real.cos α ^ d - Real.cos ((d : ℝ) * α)

/-- Continuity of the scalar objective on all real angles. -/
theorem scalarAngleValue_continuous (d : ℕ) :
    Continuous (scalarAngleValue d) := by
  change Continuous (fun α : ℝ =>
    Real.cos α ^ d - Real.cos ((d : ℝ) * α))
  exact (Real.continuous_cos.pow d).sub
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- The universal scalar function actually attains its maximum
    on the closed interval of the source theorem. -/
theorem scalarAngleValue_max_exists {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ,
      (0 ≤ α ∧ α ≤ Real.pi / (d : ℝ)) ∧
      (∀ β : ℝ,
        (0 ≤ β ∧ β ≤ Real.pi / (d : ℝ)) →
          scalarAngleValue d β ≤ scalarAngleValue d α) := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hnonempty :
      (Set.Icc (0 : ℝ) (Real.pi / (d : ℝ))).Nonempty := by
    refine ⟨0, ?_⟩
    exact ⟨le_rfl, div_nonneg Real.pi_pos.le hdpos.le⟩
  have hcompact :
      IsCompact (Set.Icc (0 : ℝ) (Real.pi / (d : ℝ))) :=
    isCompact_Icc
  obtain ⟨α, hα, hmax⟩ :=
    hcompact.exists_isMaxOn hnonempty
      (scalarAngleValue_continuous d).continuousOn
  refine ⟨α, (Set.mem_Icc.mp hα), ?_⟩
  intro β hβ
  exact hmax (Set.mem_Icc.mpr hβ)

/-- A dimension-dependent single maximum bounds every prescribed mean
    profile and is attained by an actual fair-sign probability model. -/
theorem universal_scalar_maximum_and_witness
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ r : Fin d → ℝ,
        (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
          prescribedMeanProfile r ≤ scalarAngleValue d α) ∧
      (∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
        ‖factorizationDefect fairCoin W‖ = scalarAngleValue d α) := by
  obtain ⟨α, hα, hmax⟩ := scalarAngleValue_max_exists hd
  refine ⟨α, hα.1, hα.2, ?_, ?_⟩
  · intro r hr
    obtain ⟨β, hβ0, hβπ, hBound⟩ :=
      prescribed_profile_dominated_by_scalar hd r hr
    change prescribedMeanProfile r ≤ scalarAngleValue d β at hBound
    exact hBound.trans (hmax β ⟨hβ0, hβπ⟩)
  · obtain ⟨W, hUnit, hMean, hDefect⟩ :=
      scalar_equal_angle_attained hd α hα.1 hα.2
    exact ⟨W, hUnit, hMean, hDefect⟩

/-- The same maximum bounds arbitrary dependent complex couplings. -/
theorem arbitrary_coupling_le_scalar_max
    {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ)
    (hMax : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
        prescribedMeanProfile r ≤ scalarAngleValue d α)
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i) :
    ‖factorizationDefect μ Z‖ ≤ scalarAngleValue d α := by
  exact (profile_global_prescribed_upper μ Z r hMeas hUnit hMean).trans
    (hMax r hr)

end CF.P01

end

-- Source: CF/P01/ChebyshevBridge.lean
section

/-!
# FORM P01 R90 — canonical Chebyshev bridge in every integer degree

This connects the universal scalar objective to the canonical first-kind
Chebyshev polynomial. It does not assert the global absolute norm or
classify all maximizers.
-/

namespace CF.P01

/-- Pointwise scalar-to-Chebyshev identity for arbitrary integer dimension. -/
theorem scalarAngleValue_eq_chebyshev_gap (d : ℕ) (θ : ℝ) :
    scalarAngleValue d θ =
      Real.cos θ ^ d -
        (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ) := by
  simp [scalarAngleValue, Polynomial.Chebyshev.T_real_cos]

/-- The inverse cosine gives the exact same gap on [-1,1]. -/
theorem chebyshev_gap_eq_scalar_arccos (d : ℕ) (x : ℝ)
    (hx : -1 ≤ x ∧ x ≤ 1) :
    x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x =
      scalarAngleValue d (Real.arccos x) := by
  have hcos : Real.cos (Real.arccos x) = x :=
    Real.cos_arccos hx.1 hx.2
  simpa only [hcos] using
    (scalarAngleValue_eq_chebyshev_gap d (Real.arccos x)).symm

end CF.P01

end

-- Source: CF/P01/ScalarBounds.lean
section

/-!
# FORM P01 R91: natural scalar bounds

The exact maximum from R89 is bounded above by 2 and below by
its saturated endpoint. All coefficients come from the source
trigonometric identity and ordinary real-order lemmas.
-/

namespace CF.P01

open MeasureTheory

theorem scalarAngleValue_nonneg {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ)) :
    0 ≤ scalarAngleValue d α := by
  obtain ⟨W, hunit, hmean, hdef⟩ :=
    scalar_equal_angle_attained hd α hα0 hαπ
  change 0 ≤ Real.cos α ^ d - Real.cos ((d : ℝ) * α)
  rw [← hdef]
  exact norm_nonneg _

theorem scalarAngleValue_endpoint {d : ℕ} (hd : 2 ≤ d) :
    scalarAngleValue d (Real.pi / (d : ℝ)) =
      1 + Real.cos (Real.pi / (d : ℝ)) ^ d := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hmul : (d : ℝ) * (Real.pi / (d : ℝ)) = Real.pi := by
    field_simp [ne_of_gt hdpos]
  dsimp [scalarAngleValue]
  rw [hmul, Real.cos_pi] <;> ring

theorem scalarAngleValue_le_two {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ)) :
    scalarAngleValue d α ≤ 2 := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hαhalf : α ≤ Real.pi / 2 := by
    have hπdiv : Real.pi / (d : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hdpos).2
      calc
        Real.pi = (Real.pi / 2) * 2 := by ring
        _ ≤ (Real.pi / 2) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
    exact hαπ.trans hπdiv
  have hcos0 : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα0], hαhalf⟩
  have hcos1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hpow : Real.cos α ^ d ≤ 1 := by
    calc
      Real.cos α ^ d ≤ (1 : ℝ) ^ d := pow_le_pow_left₀ hcos0 hcos1 d
      _ = 1 := one_pow d
  have hcoslower : -1 ≤ Real.cos ((d : ℝ) * α) :=
    Real.neg_one_le_cos _
  dsimp [scalarAngleValue]
  linarith

theorem scalarAngleValue_universal_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
        scalarAngleValue d β ≤ scalarAngleValue d α) ∧
      (1 + Real.cos (Real.pi / (d : ℝ)) ^ d ≤
        scalarAngleValue d α) ∧
      scalarAngleValue d α ≤ 2 := by
  obtain ⟨α, hα, hmax⟩ := scalarAngleValue_max_exists hd
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  refine ⟨α, hα.1, hα.2, ?_, ?_, ?_⟩
  · intro β hβ0 hβπ
    exact hmax β ⟨hβ0, hβπ⟩
  · rw [← scalarAngleValue_endpoint hd]
    exact hmax _ ⟨div_nonneg Real.pi_pos.le hdpos.le, le_rfl⟩
  · exact scalarAngleValue_le_two hd α hα.1 hα.2

end CF.P01

end

-- Source: CF/P01/ScalarAsymptotic.lean
section

/-!
# FORM P01 R95 — exact natural-coefficient approach to two

This obtains the quantitative universal rate from the already kernel-verified
scalar extremum. Only the cosine quadratic lower bound and Bernoulli's
inequality are used. The estimate is a strictly stronger assertion than
convergence of the finite-dimensional sharp constants.
-/

namespace CF.P01

/-- An exact sharp maximizer has nonnegative gap from two, at most π²/(2d).
    No numerical approximation or case enumeration occurs in this proof. -/
theorem scalar_max_quantitative_rate
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
        scalarAngleValue d β ≤ scalarAngleValue d α) ∧
      0 ≤ 2 - scalarAngleValue d α ∧
      2 - scalarAngleValue d α ≤ Real.pi ^ 2 / (2 * (d : ℝ)) := by
  obtain ⟨α, hα0, hαπ, hMax, hEndpoint, hUpper⟩ :=
    scalarAngleValue_universal_bounds hd
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  let x : ℝ := Real.pi / (d : ℝ)
  have hcosLower : 1 - x ^ 2 / 2 ≤ Real.cos x :=
    Real.one_sub_sq_div_two_le_cos
  have hscale :
      (d : ℝ) * (1 - x ^ 2 / 2) ≤ (d : ℝ) * Real.cos x :=
    mul_le_mul_of_nonneg_left hcosLower hdpos.le
  have hBernoulli :
      1 + (d : ℝ) * (Real.cos x - 1) ≤ Real.cos x ^ d := by
    exact one_add_mul_sub_le_pow (a := Real.cos x)
      (Real.neg_one_le_cos x) d
  have hPowerLower :
      1 - (d : ℝ) * x ^ 2 / 2 ≤ Real.cos x ^ d := by
    nlinarith [hscale, hBernoulli]
  have hFraction :
      (d : ℝ) * x ^ 2 / 2 = Real.pi ^ 2 / (2 * (d : ℝ)) := by
    dsimp [x]
    field_simp [ne_of_gt hdpos]
    <;> ring
  have hRateEndpoint :
      1 - Real.pi ^ 2 / (2 * (d : ℝ)) ≤ Real.cos x ^ d := by
    rw [← hFraction]
    exact hPowerLower
  have hEndpoint' : 1 + Real.cos x ^ d ≤ scalarAngleValue d α := by
    simpa only [x] using hEndpoint
  refine ⟨α, hα0, hαπ, hMax, by linarith, ?_⟩
  linarith [hRateEndpoint, hEndpoint']

/-- Explicit epsilon consequence of the source constant estimate. -/
theorem scalar_max_epsilon_rate
    {d : ℕ} (hd : 2 ≤ d) (ε : ℝ)
    (hε : 0 < ε) (hdlarge : Real.pi ^ 2 < 2 * (d : ℝ) * ε) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
        scalarAngleValue d β ≤ scalarAngleValue d α) ∧
      0 ≤ 2 - scalarAngleValue d α ∧
      2 - scalarAngleValue d α < ε := by
  obtain ⟨α, hα0, hαπ, hMax, hNonneg, hRate⟩ :=
    scalar_max_quantitative_rate hd
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hdenom : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hright : Real.pi ^ 2 < ε * (2 * (d : ℝ)) := by
    nlinarith [hdlarge]
  have hsmall : Real.pi ^ 2 / (2 * (d : ℝ)) < ε :=
    (div_lt_iff₀ hdenom).2 hright
  exact ⟨α, hα0, hαπ, hMax, hNonneg, hRate.trans_lt hsmall⟩

end CF.P01

end

-- Source: CF/P01/UniversalComplexEnvelope.lean
section

/-!
# FORM P01 R96 — truly universal complex dependence bound

No prescribed marginal norms are assumed. Their admissibility follows
from measurable unit-disk coordinates on an arbitrary probability space.
The same universal scalar maximum is attained by the common fair-sign
coupling, and its gap from two has an explicit dimension-dependent rate.
-/

namespace CF.P01

open MeasureTheory

/-- General P01 upper bound, without fixing marginal norms, together
    with an attaining probability coupling and quantitative sharp rate. -/
theorem universal_complex_defect_no_prescribed_means
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i, Measurable (Z i))
    (hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      ‖factorizationDefect μ Z‖ ≤ scalarAngleValue d α ∧
      0 ≤ 2 - scalarAngleValue d α ∧
      2 - scalarAngleValue d α ≤ Real.pi ^ 2 / (2 * (d : ℝ)) ∧
      (∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂fairCoin) = (Real.cos α : ℂ)) ∧
        ‖factorizationDefect fairCoin W‖ = scalarAngleValue d α) := by
  obtain ⟨α, hα0, hαπ, hMax, hGapNonneg, hGapRate⟩ :=
    scalar_max_quantitative_rate hd
  have hProf : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
        prescribedMeanProfile r ≤ scalarAngleValue d α := by
    intro r hr
    obtain ⟨β, hβ0, hβπ, hBound⟩ :=
      prescribed_profile_dominated_by_scalar hd r hr
    change prescribedMeanProfile r ≤ scalarAngleValue d β at hBound
    exact hBound.trans (hMax β hβ0 hβπ)
  let r : Fin d → ℝ := fun i => ‖∫ ω, Z i ω ∂μ‖
  have hInt : ∀ i, Integrable (Z i) μ := by
    intro i
    exact unitDisk_integrable μ (Z i) (hMeas i) (hUnit i)
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    exact ⟨norm_nonneg _, complex_mean_norm_le_one μ (Z i) (hInt i) (hUnit i)⟩
  have hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i := by
    intro i
    rfl
  have hUpper :=
    arbitrary_coupling_le_scalar_max hd α hProf μ Z r hr hMeas hUnit hMean
  obtain ⟨W, hWUnit, hWMean, hWDefect⟩ :=
    scalar_equal_angle_attained hd α hα0 hαπ
  exact ⟨α, hα0, hαπ, hUpper, hGapNonneg, hGapRate,
    ⟨W, hWUnit, hWMean, hWDefect⟩⟩

end CF.P01

end

-- Source: CF/P01/StrictMidpointGain.lean
section

/-!
# FORM P01 R97 candidate — strict two-coordinate angular smoothing

Replacing the pair (alpha, zero) by (alpha/2, alpha/2) preserves
the total angle but strictly increases its cosine product for every
positive alpha with positive cosine. No optimizer derivative is used.
The dimension-changing finite-family bridge is a separate gate.
-/

namespace CF.P01

/-- Exact trigonometric gain of replacing (alpha,0) by its midpoint pair. -/
theorem cosine_pair_midpoint_identity (α : ℝ) :
    Real.cos (α / 2) ^ 2 - Real.cos α =
      Real.sin (α / 2) ^ 2 := by
  have ht := Real.cos_two_mul' (α / 2)
  have h2 : (2 : ℝ) * (α / 2) = α := by ring
  rw [h2] at ht
  linarith

theorem cosine_pair_midpoint_strict (α : ℝ)
    (hα0 : 0 < α) (hαπ : α < Real.pi) :
    Real.cos α < Real.cos (α / 2) ^ 2 := by
  have hs : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsq : 0 < Real.sin (α / 2) ^ 2 := pow_pos hs _
  have hid := cosine_pair_midpoint_identity α
  linarith

/-- Positive common factors preserve the strict midpoint improvement. -/
theorem cosine_pair_product_strict
    {d : ℕ} (hd : 1 ≤ d) (α : ℝ)
    (hcos : 0 < Real.cos α)
    (hα0 : 0 < α) (hαπ : α < Real.pi) :
    Real.cos α ^ d <
      Real.cos α ^ (d - 1) * Real.cos (α / 2) ^ 2 := by
  have heq : d - 1 + 1 = d := by omega
  have hfac : 0 < Real.cos α ^ (d - 1) := pow_pos hcos _
  have hgain := cosine_pair_midpoint_strict α hα0 hαπ
  calc
    Real.cos α ^ d = Real.cos α ^ (d - 1 + 1) := by rw [heq]
    _ = Real.cos α ^ (d - 1) * Real.cos α := pow_succ _ _
    _ < Real.cos α ^ (d - 1) * Real.cos (α / 2) ^ 2 :=
      mul_lt_mul_of_pos_left hgain hfac

end CF.P01

end

-- Source: CF/P01/ScalarLimit.lean
section

/-!
# FORM P01 R97 candidate — integer sharp constants converge to two

Select a genuine scalar maximizer in each dimension, prove the
value is independent of the selection, and deduce Filter.Tendsto
directly from the natural quantitative error bound in R95.
-/

namespace CF.P01

noncomputable def sharpScalarConstant (d : ℕ) : ℝ :=
  if hd : 2 ≤ d then
    scalarAngleValue d (Classical.choose (scalar_max_quantitative_rate hd))
  else 0

theorem sharpScalarConstant_eq_of_maximizer
    {d : ℕ} (hd : 2 ≤ d) (α : ℝ)
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ))
    (hmax : ∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
      scalarAngleValue d β ≤ scalarAngleValue d α) :
    sharpScalarConstant d = scalarAngleValue d α := by
  have hspec := Classical.choose_spec (scalar_max_quantitative_rate hd)
  obtain ⟨hchosen0, hchosenπ, hchosenMax, _, _⟩ := hspec
  have heq :
      scalarAngleValue d (Classical.choose (scalar_max_quantitative_rate hd)) =
        scalarAngleValue d α := by
    apply le_antisymm
    · exact hmax _ hchosen0 hchosenπ
    · exact hchosenMax α hα0 hαπ
  simpa [sharpScalarConstant, hd] using heq

theorem sharpScalarConstant_rate {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ 2 - sharpScalarConstant d ∧
    2 - sharpScalarConstant d ≤ Real.pi ^ 2 / (2 * (d : ℝ)) := by
  have hspec := Classical.choose_spec (scalar_max_quantitative_rate hd)
  obtain ⟨_, _, _, hgap0, hgapRate⟩ := hspec
  simpa [sharpScalarConstant, hd] using
    (show 0 ≤ 2 - scalarAngleValue d (Classical.choose
        (scalar_max_quantitative_rate hd)) ∧
      2 - scalarAngleValue d (Classical.choose
        (scalar_max_quantitative_rate hd)) ≤
          Real.pi ^ 2 / (2 * (d : ℝ)) from ⟨hgap0, hgapRate⟩)

/-- Exact filter convergence of the universal P01 integer constants to 2. -/
theorem sharpScalarConstant_tendsto_two :
    Filter.Tendsto (fun d : ℕ => sharpScalarConstant d) Filter.atTop
      (nhds (2 : ℝ)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi ^ 2 / (2 * ε))
  refine ⟨max 2 N, ?_⟩
  intro d hd
  have hd2 : 2 ≤ d := by omega
  have hNle : N ≤ d := by omega
  have hNreal : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hNle
  have hbig : Real.pi ^ 2 / (2 * ε) < (d : ℝ) :=
    lt_of_lt_of_le hN hNreal
  have hεden : (0 : ℝ) < 2 * ε := by positivity
  have hquad : Real.pi ^ 2 < (d : ℝ) * (2 * ε) :=
    (div_lt_iff₀ hεden).mp hbig
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hden : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hratelt : Real.pi ^ 2 / (2 * (d : ℝ)) < ε := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [hquad]
  obtain ⟨hgap0, hgapLe⟩ := sharpScalarConstant_rate hd2
  have hdist : dist (sharpScalarConstant d) 2 =
      2 - sharpScalarConstant d := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hgap0]
  rw [hdist]
  exact hgapLe.trans_lt hratelt

end CF.P01

end

-- Source: CF/P01/DimensionAngleLift.lean
section

/-!
# FORM P01 R98 — exact finite-index angle lift for strict dimensional growth

An (n+3)-angle equal configuration is lifted to n+4 angles by replacing
one angle alpha with two angles alpha/2. Every identity is symbolic:
no sampled angles, interval certificates, or search over cases.
-/

namespace CF.P01

/-- Two half-angles and n+2 untouched copies of alpha. -/
noncomputable def splitAngleArray (n : ℕ) (α : ℝ) : Fin (n + 4) → ℝ :=
  Fin.cons (α / 2) (Fin.cons (α / 2) (fun _ : Fin (n + 2) => α))

/-- The lifted angle sum is exactly the original (n+3)-angle sum. -/
theorem splitAngleArray_sum (n : ℕ) (α : ℝ) :
    (∑ i : Fin (n + 4), splitAngleArray n α i) =
      (n + 3 : ℝ) * α := by
  unfold splitAngleArray
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_const]
  simp only [Finset.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The product replaces one factor cos(alpha) by cos(alpha/2)^2. -/
theorem splitAngleArray_cos_product (n : ℕ) (α : ℝ) :
    (∏ i : Fin (n + 4), Real.cos (splitAngleArray n α i)) =
      Real.cos α ^ (n + 2) * Real.cos (α / 2) ^ 2 := by
  unfold splitAngleArray
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Finset.prod_const]
  simp only [Finset.card_fin]
  ring

/-- The two-half-angle construction preserves the first quadrant. -/
theorem splitAngleArray_first_quadrant (n : ℕ) (α : ℝ)
    (hα0 : 0 ≤ α) (hαhalf : α ≤ Real.pi / 2) :
    ∀ i : Fin (n + 4),
      0 ≤ splitAngleArray n α i ∧
        splitAngleArray n α i ≤ Real.pi / 2 := by
  have hh0 : 0 ≤ α / 2 := by positivity
  have hh2 : α / 2 ≤ Real.pi / 2 := by linarith
  intro i
  induction i using Fin.cases with
  | zero =>
      simpa [splitAngleArray] using
        (show 0 ≤ α / 2 ∧ α / 2 ≤ Real.pi / 2 from ⟨hh0, hh2⟩)
  | succ j =>
      induction j using Fin.cases with
      | zero =>
          simpa [splitAngleArray] using
            (show 0 ≤ α / 2 ∧ α / 2 ≤ Real.pi / 2 from ⟨hh0, hh2⟩)
      | succ k =>
          simpa [splitAngleArray] using
            (show 0 ≤ α ∧ α ≤ Real.pi / 2 from ⟨hα0, hαhalf⟩)

end CF.P01

end

-- Source: CF/P01/StrictDimensionGrowth.lean
section

/-!
# FORM P01 R99 — strict growth of the sharp dependence constant

For d >= 3 the maximizing d-angle vector is enlarged by splitting one
positive angle alpha into two halves. The sum is unchanged, and
the product of cosines grows strictly. The exact P01 global profile
then bounds this explicitly constructed (d+1)-angle value by the
(d+1)-dimensional sharp constant. The exceptional d=2 case is
handled analytically via the double-angle identity and the endpoint
in dimension three. No differentiability, numerical solver, or
certificate is required.
-/

namespace CF.P01

/-- Every fixed-marginal P01 profile lies below the actual dimension
    dependent scalar maximum, with the chosen maximizer eliminated. -/
theorem prescribed_profile_le_sharpScalarConstant
    {d : ℕ} (hd : 2 ≤ d) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    prescribedMeanProfile r ≤ sharpScalarConstant d := by
  obtain ⟨β, hβ0, hβπ, hBound⟩ :=
    prescribed_profile_dominated_by_scalar hd r hr
  obtain ⟨α, hα0, hαπ, hMax, _, _⟩ :=
    scalar_max_quantitative_rate hd
  have hEq := sharpScalarConstant_eq_of_maximizer
    hd α hα0 hαπ hMax
  change prescribedMeanProfile r ≤ scalarAngleValue d β at hBound
  calc
    prescribedMeanProfile r ≤ scalarAngleValue d β := hBound
    _ ≤ scalarAngleValue d α := hMax β hβ0 hβπ
    _ = sharpScalarConstant d := hEq.symm

/-- Strict growth from dimension n+3 to n+4 by a symbolic
    two-half-angle P01 profile in the enlarged dimension. -/
theorem sharpScalarConstant_strict_succ_three (n : ℕ) :
    sharpScalarConstant (n + 3) <
      sharpScalarConstant (n + 4) := by
  have hd : 2 ≤ n + 3 := by omega
  obtain ⟨α, hα0, hαπ, hMax, hEndpoint, _⟩ :=
    scalarAngleValue_universal_bounds hd
  have hdpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have hdgt : (2 : ℝ) < ((n + 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 < n + 3 by omega)
  have hπhalf : Real.pi / ((n + 3 : ℕ) : ℝ) < Real.pi / 2 := by
    apply (div_lt_iff₀ hdpos).2
    calc
      Real.pi = (Real.pi / 2) * 2 := by ring
      _ < (Real.pi / 2) * ((n + 3 : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_left hdgt (by positivity)
  have hαhalf : α < Real.pi / 2 := hαπ.trans_lt hπhalf
  have hπdiv0 : 0 ≤ Real.pi / ((n + 3 : ℕ) : ℝ) :=
    div_nonneg Real.pi_pos.le hdpos.le
  have hcosBoundary : 0 ≤ Real.cos (Real.pi / ((n + 3 : ℕ) : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hπdiv0], hπhalf.le⟩
  have hValuePos : 0 < scalarAngleValue (n + 3) α := by
    have hPow : 0 ≤ Real.cos (Real.pi / ((n + 3 : ℕ) : ℝ)) ^ (n + 3) :=
      pow_nonneg hcosBoundary _
    linarith [hEndpoint]
  have hαpos : 0 < α := by
    by_contra hnot
    have hzero : α = 0 := le_antisymm (le_of_not_gt hnot) hα0
    subst α
    simp [scalarAngleValue] at hValuePos
  have hcosPos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαhalf⟩
  let θ : Fin (n + 4) → ℝ := splitAngleArray n α
  let r : Fin (n + 4) → ℝ := fun i => Real.cos (θ i)
  have hθrange : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2 :=
    splitAngleArray_first_quadrant n α hα0 hαhalf.le
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    exact ⟨Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(hθrange i).1], (hθrange i).2⟩,
      Real.cos_le_one _⟩
  have hArccos (i : Fin (n + 4)) :
      Real.arccos (r i) = θ i := by
    change Real.arccos (Real.cos (θ i)) = θ i
    exact Real.arccos_cos (hθrange i).1
      (by linarith [(hθrange i).2, Real.pi_pos])
  have hSum :
      (∑ i : Fin (n + 4), Real.arccos (r i)) =
        ((n + 3 : ℕ) : ℝ) * α := by
    calc
      (∑ i : Fin (n + 4), Real.arccos (r i)) =
          (∑ i : Fin (n + 4), θ i) :=
        Finset.sum_congr rfl (by intro i hi; exact hArccos i)
      _ = ((n + 3 : ℕ) : ℝ) * α := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using
          (splitAngleArray_sum n α)
  have hSumLe : ((n + 3 : ℕ) : ℝ) * α ≤ Real.pi := by
    have h := (le_div_iff₀ hdpos).1 hαπ
    nlinarith
  have hUnsat :
      (∑ i : Fin (n + 4), Real.arccos (r i)) ≤ Real.pi := by
    rw [hSum]
    exact hSumLe
  have hProd :
      (∏ i : Fin (n + 4), r i) =
        Real.cos α ^ (n + 2) * Real.cos (α / 2) ^ 2 := by
    change (∏ i : Fin (n + 4), Real.cos (splitAngleArray n α i)) = _
    exact splitAngleArray_cos_product n α
  have hProfile :
      prescribedMeanProfile r =
        Real.cos α ^ (n + 2) * Real.cos (α / 2) ^ 2 -
          Real.cos (((n + 3 : ℕ) : ℝ) * α) := by
    rw [prescribedMeanProfile_unsaturated r hUnsat, hSum, hProd]
  have hGain :
      Real.cos α ^ (n + 3) <
        Real.cos α ^ (n + 2) * Real.cos (α / 2) ^ 2 := by
    simpa only [show n + 3 - 1 = n + 2 by omega] using
      (cosine_pair_product_strict (d := n + 3)
        (by omega) α hcosPos hαpos (by linarith [hαhalf, Real.pi_pos]))
  have hProfileStrict :
      scalarAngleValue (n + 3) α < prescribedMeanProfile r := by
    rw [hProfile]
    change Real.cos α ^ (n + 3) -
        Real.cos (((n + 3 : ℕ) : ℝ) * α) <
          Real.cos α ^ (n + 2) * Real.cos (α / 2) ^ 2 -
            Real.cos (((n + 3 : ℕ) : ℝ) * α)
    exact sub_lt_sub_right hGain _
  have hEq := sharpScalarConstant_eq_of_maximizer
    hd α hα0 hαπ hMax
  calc
    sharpScalarConstant (n + 3) =
        scalarAngleValue (n + 3) α := hEq
    _ < prescribedMeanProfile r := hProfileStrict
    _ ≤ sharpScalarConstant (n + 4) :=
      prescribed_profile_le_sharpScalarConstant (by omega) r hr

/-- Dimension-changing strict growth for every integer dimension d >= 3. -/
theorem sharpScalarConstant_strict_succ_of_three
    {d : ℕ} (hd : 3 ≤ d) :
    sharpScalarConstant d < sharpScalarConstant (d + 1) := by
  have h1 : d - 3 + 3 = d := by omega
  have h2 : d - 3 + 4 = d + 1 := by omega
  simpa only [h1, h2] using sharpScalarConstant_strict_succ_three (d - 3)

/-- The degree-two scalar objective never exceeds one. -/
theorem scalarAngleValue_two_le_one (α : ℝ) :
    scalarAngleValue 2 α ≤ 1 := by
  change Real.cos α ^ 2 - Real.cos (2 * α) ≤ 1
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos α)]

/-- The sharp degree-two constant is bounded by one, analytically. -/
theorem sharpScalarConstant_two_le_one :
    sharpScalarConstant 2 ≤ 1 := by
  obtain ⟨α, hα0, hαπ, hMax, _, _⟩ :=
    scalar_max_quantitative_rate (by decide : 2 ≤ 2)
  rw [sharpScalarConstant_eq_of_maximizer (by decide : 2 ≤ 2)
    α hα0 hαπ hMax]
  exact scalarAngleValue_two_le_one α

/-- The degree-three endpoint already improves strictly on one. -/
theorem sharpScalarConstant_three_gt_one :
    (1 : ℝ) < sharpScalarConstant 3 := by
  obtain ⟨α, hα0, hαπ, hMax, hEndpoint, _⟩ :=
    scalarAngleValue_universal_bounds (by decide : 2 ≤ 3)
  rw [sharpScalarConstant_eq_of_maximizer (by decide : 2 ≤ 3)
    α hα0 hαπ hMax]
  norm_num only [Nat.cast_ofNat] at hEndpoint
  rw [Real.cos_pi_div_three] at hEndpoint
  norm_num at hEndpoint
  linarith

/-- The original P01 source assertion: strictly increasing sharp
    universal constants in every consecutive integer dimension >=2. -/
theorem sharpScalarConstant_strict_succ
    {d : ℕ} (hd : 2 ≤ d) :
    sharpScalarConstant d < sharpScalarConstant (d + 1) := by
  by_cases h2 : d = 2
  · subst d
    simpa using
      (lt_of_le_of_lt sharpScalarConstant_two_le_one
        sharpScalarConstant_three_gt_one)
  · exact sharpScalarConstant_strict_succ_of_three (by omega)

end CF.P01

end

-- Source: CF/P01/RealFourierBridge.lean
section

/-!
# FORM P01 R100 — Fourier dependence for real-valued random coordinates

This is the literal characteristic-function factorization defect, with
a supremum over all real frequency vectors, and no moment assumptions.
Measurability and modulus one are inherited from complex exponentials.
For vector-valued random blocks see the subsequent block bridge.

Scientific source: PAPERS/P01_CFPROFILE/main.tex,
SHA-256 abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

open MeasureTheory

theorem angularPhase_continuous : Continuous angularPhase := by
  change Continuous (fun t : ℝ =>
    Complex.exp ((t : ℂ) * Complex.I))
  exact Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul_const Complex.I)

theorem angularPhase_norm_one (u : ℝ) :
    ‖angularPhase u‖ = 1 := by
  simp [angularPhase, Complex.norm_exp]

/-- Fourier factorization defect at a specified real frequency vector. -/
noncomputable def realBlockFourierGap
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) (t : Fin d → ℝ) : ℝ :=
  ‖factorizationDefect μ
    (fun i ω => angularPhase (t i * X i ω))‖

theorem realBlockFourierGap_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (t : Fin d → ℝ) :
    realBlockFourierGap μ X t ≤ sharpScalarConstant d := by
  let Z : Fin d → Ω → ℂ :=
    fun i ω => angularPhase (t i * X i ω)
  have hMeas : ∀ i, Measurable (Z i) := by
    intro i
    exact angularPhase_continuous.measurable.comp
      (measurable_const.mul (hX i))
  have hUnit : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1 := by
    intro i
    exact Filter.Eventually.of_forall (fun ω => by
      change ‖angularPhase (t i * X i ω)‖ ≤ 1
      exact le_of_eq (angularPhase_norm_one _))
  let r : Fin d → ℝ := fun i => ‖∫ ω, Z i ω ∂μ‖
  have hInt : ∀ i, Integrable (Z i) μ := by
    intro i
    exact unitDisk_integrable μ (Z i) (hMeas i) (hUnit i)
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    exact ⟨norm_nonneg _,
      complex_mean_norm_le_one μ (Z i) (hInt i) (hUnit i)⟩
  have hMean : ∀ i, ‖∫ ω, Z i ω ∂μ‖ = r i := by
    intro i
    rfl
  have hUpper : ‖factorizationDefect μ Z‖ ≤
      prescribedMeanProfile r :=
    profile_global_prescribed_upper μ Z r hMeas hUnit hMean
  change ‖factorizationDefect μ Z‖ ≤ sharpScalarConstant d
  exact hUpper.trans
    (prescribed_profile_le_sharpScalarConstant hd r hr)

/-- Characteristic-function dependence for real-valued blocks. -/
noncomputable def realBlockFourierDependence
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ}
    (X : Fin d → Ω → ℝ) : ℝ :=
  sSup (Set.range (realBlockFourierGap μ X))

/-- The sharp P01 bound holds uniformly over all frequencies. -/
theorem realBlockFourierDependence_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    realBlockFourierDependence μ X ≤ sharpScalarConstant d := by
  unfold realBlockFourierDependence
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨t, rfl⟩
  exact realBlockFourierGap_le_sharpScalarConstant μ hd X hX t

end CF.P01

end

-- Source: CF/P01/RealFourierSharp.lean
section

/-!
# FORM P01 R101 — real fair signs attain the universal Fourier constant

For every integer d >= 2 a common uniform sign is an actual real-valued
joint distribution reaching the global Fourier supremum. The proof
identifies its Fourier phases with the previously checked angular
common-sign coupling, and uses the actual supremum theorem.
-/

namespace CF.P01

open MeasureTheory

/-- The P01 fair-sign Bernoulli distribution is a probability measure. -/
instance fairCoin_isProbabilityMeasure : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

theorem realBlockFourierDependence_sharp_fair_sign
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ X : Fin d → Bool → ℝ,
      (∀ i, Measurable (X i)) ∧
      realBlockFourierDependence fairCoin X =
        sharpScalarConstant d := by
  obtain ⟨α, hα0, hαπ, hMax, _, _⟩ :=
    scalar_max_quantitative_rate hd
  let X : Fin d → Bool → ℝ :=
    fun _ b => if b then 1 else -1
  let t : Fin d → ℝ := fun _ => α
  let θ : Fin d → ℝ := fun _ => α
  have hX : ∀ i, Measurable (X i) := by
    intro i
    exact measurable_of_finite (X i)
  have hdim : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hαhalf : α ≤ Real.pi / 2 := by
    have hFrac : Real.pi / (d : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hdim).2
      calc
        Real.pi = (Real.pi / 2) * 2 := by ring
        _ ≤ (Real.pi / 2) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
    exact hαπ.trans hFrac
  have hcos : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hα0], hαhalf⟩
  have hθ0 : ∀ i, 0 ≤ θ i := fun _ => hα0
  have hθcos : ∀ i, 0 ≤ Real.cos (θ i) := fun _ => hcos
  have hSum :
      (∑ i : Fin d, θ i) = (d : ℝ) * α := by
    simp [θ, Finset.sum_const, nsmul_eq_mul]
  have hProd :
      (∏ i : Fin d, Real.cos (θ i)) =
        Real.cos α ^ d := by simp [θ]
  have hSumLe : (∑ i : Fin d, θ i) ≤ Real.pi := by
    rw [hSum]
    have h := (le_div_iff₀ hdim).1 hαπ
    nlinarith
  have hAtt :=
    common_sign_profile_attained θ hθ0 hθcos hSumLe
  have hAtt' :
      ‖factorizationDefect fairCoin
          (fun i b => angularCommonSign θ b i)‖ =
        scalarAngleValue d α := by
    rw [hSum, hProd] at hAtt
    exact hAtt
  have hPhaseEq :
      (fun i b => angularPhase (t i * X i b)) =
        (fun i b => angularCommonSign θ b i) := by
    funext i b
    cases b <;> simp [X, t, θ, angularCommonSign]
  have hFrequency :
      realBlockFourierGap fairCoin X t = scalarAngleValue d α := by
    unfold realBlockFourierGap
    rw [hPhaseEq]
    exact hAtt'
  have hEq := sharpScalarConstant_eq_of_maximizer
    hd α hα0 hαπ hMax
  have hBounded :
      BddAbove (Set.range (realBlockFourierGap fairCoin X)) := by
    refine ⟨sharpScalarConstant d, ?_⟩
    rintro v ⟨t', rfl⟩
    exact realBlockFourierGap_le_sharpScalarConstant
      fairCoin hd X hX t'
  have hLower :
      sharpScalarConstant d ≤ realBlockFourierDependence fairCoin X := by
    calc
      sharpScalarConstant d =
          realBlockFourierGap fairCoin X t :=
        hEq.trans hFrequency.symm
      _ ≤ realBlockFourierDependence fairCoin X := by
        unfold realBlockFourierDependence
        exact le_csSup hBounded ⟨t, rfl⟩
  have hUpper :=
    realBlockFourierDependence_le_sharpScalarConstant
      fairCoin hd X hX
  exact ⟨X, hX, le_antisymm hUpper hLower⟩

end CF.P01

end

-- Source: CF/P01/RealVectorFourierBridge.lean
section

/-!
# FORM P01 R102 — genuine vector-block Fourier dependence

The source P01 uses random blocks X_i in R^(m_i) with independent
integer coordinate dimensions. The Fourier exponent is the exact finite
dot product sum_k t_i,k X_i,k. There are no moment or density hypotheses.

The sharpness gate is inherited from the dimension-one embedding,
which is itself an admissible special case of the vector-block source.
Scientific source P01/main.tex SHA-256:
abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

open MeasureTheory

/-- Euclidean frequency pairing on a dependent finite-dimensional block. -/
noncomputable def realVectorBlockPhase
    {Ω : Type*} {d : ℕ}
    (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (t : (i : Fin d) → Fin (m i) → ℝ)
    (i : Fin d) (ω : Ω) : ℝ :=
  ∑ k : Fin (m i), t i k * X i ω k

/-- The fixed-frequency characteristic-function factorization gap for
    genuinely vector-valued blocks. -/
noncomputable def realVectorBlockFourierGap
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (t : (i : Fin d) → Fin (m i) → ℝ) : ℝ :=
  ‖factorizationDefect μ (fun i ω =>
    angularPhase (realVectorBlockPhase m X t i ω))‖

/-- Explicit source form: the joint characteristic function minus
    the product of the marginal characteristic functions. -/
theorem realVectorBlockFourierGap_eq_characteristic_difference
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (t : (i : Fin d) → Fin (m i) → ℝ) :
    realVectorBlockFourierGap μ m X t =
      ‖(∫ ω, angularPhase
            (∑ i : Fin d, realVectorBlockPhase m X t i ω) ∂μ)
        - ∏ i : Fin d,
            (∫ ω, angularPhase (realVectorBlockPhase m X t i ω) ∂μ)‖ := by
  unfold realVectorBlockFourierGap factorizationDefect
  simp_rw [angularPhase_prod]

theorem realVectorBlockFourierGap_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k))
    (t : (i : Fin d) → Fin (m i) → ℝ) :
    realVectorBlockFourierGap μ m X t ≤ sharpScalarConstant d := by
  let Y : Fin d → Ω → ℝ :=
    fun i ω => realVectorBlockPhase m X t i ω
  have hY : ∀ i, Measurable (Y i) := by
    intro i
    change Measurable (fun ω : Ω => ∑ k : Fin (m i), t i k * X i ω k)
    exact Finset.measurable_sum _ (fun k _ =>
      measurable_const.mul (hX i k))
  have hScalar := realBlockFourierGap_le_sharpScalarConstant
    μ hd Y hY (fun _ => 1)
  simpa [realBlockFourierGap, realVectorBlockFourierGap,
    Y, one_mul] using hScalar

/-- Source supremum over all vector frequencies. -/
noncomputable def realVectorBlockFourierDependence
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ) : ℝ :=
  sSup (Set.range (realVectorBlockFourierGap μ m X))

/-- Uniform characteristic-function bound for arbitrary finite vector
    block dimensions, arbitrary dependence and no moment assumptions. -/
theorem realVectorBlockFourierDependence_le_sharpScalarConstant
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ)
    (X : (i : Fin d) → Ω → Fin (m i) → ℝ)
    (hX : ∀ i k, Measurable (fun ω => X i ω k)) :
    realVectorBlockFourierDependence μ m X ≤ sharpScalarConstant d := by
  unfold realVectorBlockFourierDependence
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨t, rfl⟩
  exact realVectorBlockFourierGap_le_sharpScalarConstant
    μ hd m X hX t

/-- The dimension-one block embedding preserves every Fourier gap. -/
theorem realBlockFourierGap_eq_vectorOne
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (X : Fin d → Ω → ℝ) (t : Fin d → ℝ) :
    realBlockFourierGap μ X t =
      realVectorBlockFourierGap μ (fun _ : Fin d => 1)
        (fun i ω (_ : Fin 1) => X i ω)
        (fun i (_ : Fin 1) => t i) := by
  simp [realBlockFourierGap, realVectorBlockFourierGap,
    realVectorBlockPhase, Fin.sum_univ_one]

/-- Real scalar blocks embed isometrically into real one-dimensional
    vector blocks at the level of the complete Fourier supremum. -/
theorem realBlockFourierDependence_eq_vectorOne
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 2 ≤ d)
    (X : Fin d → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    realBlockFourierDependence μ X =
      realVectorBlockFourierDependence μ (fun _ : Fin d => 1)
        (fun i ω (_ : Fin 1) => X i ω) := by
  let Y : (i : Fin d) → Ω → Fin 1 → ℝ :=
    fun i ω _ => X i ω
  have hY : ∀ i k, Measurable (fun ω => Y i ω k) :=
    fun i k => hX i
  have hBoundScalar :
      BddAbove (Set.range (realBlockFourierGap μ X)) := by
    refine ⟨sharpScalarConstant d, ?_⟩
    rintro v ⟨t, rfl⟩
    exact realBlockFourierGap_le_sharpScalarConstant μ hd X hX t
  have hBoundVector :
      BddAbove (Set.range
        (realVectorBlockFourierGap μ (fun _ : Fin d => 1) Y)) := by
    refine ⟨sharpScalarConstant d, ?_⟩
    rintro v ⟨t, rfl⟩
    exact realVectorBlockFourierGap_le_sharpScalarConstant
      μ hd (fun _ : Fin d => 1) Y hY t
  apply le_antisymm
  · unfold realBlockFourierDependence
    apply csSup_le (Set.range_nonempty _)
    rintro v ⟨t, rfl⟩
    have ht :
        realBlockFourierGap μ X t =
          realVectorBlockFourierGap μ (fun _ : Fin d => 1)
            Y (fun i (_ : Fin 1) => t i) := by
      simpa only [Y] using realBlockFourierGap_eq_vectorOne μ X t
    rw [ht]
    unfold realVectorBlockFourierDependence
    exact le_csSup hBoundVector ⟨(fun i (_ : Fin 1) => t i), rfl⟩
  · unfold realVectorBlockFourierDependence
    apply csSup_le (Set.range_nonempty _)
    rintro v ⟨t, rfl⟩
    let u : Fin d → ℝ := fun i => t i 0
    have hT (i : Fin d) (k : Fin 1) : t i k = t i 0 := by
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk]
    have ht :
        realVectorBlockFourierGap μ (fun _ : Fin d => 1) Y t =
          realBlockFourierGap μ X u := by
      simp [realVectorBlockFourierGap, realBlockFourierGap,
        realVectorBlockPhase, Y, u, Fin.sum_univ_one, hT]
    rw [ht]
    unfold realBlockFourierDependence
    exact le_csSup hBoundScalar ⟨u, rfl⟩

/-- Sharpness for the original vector-block problem:
    one-dimensional real fair signs already reach the universal bound. -/
theorem realVectorBlockFourierDependence_sharp_fair_sign
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ X : (i : Fin d) → Bool → Fin 1 → ℝ,
      (∀ i k, Measurable (fun ω => X i ω k)) ∧
      realVectorBlockFourierDependence fairCoin (fun _ : Fin d => 1) X =
        sharpScalarConstant d := by
  obtain ⟨X, hX, hSharp⟩ := realBlockFourierDependence_sharp_fair_sign hd
  refine ⟨(fun i b (_ : Fin 1) => X i b), ?_, ?_⟩
  · intro i k
    exact hX i
  · rw [← realBlockFourierDependence_eq_vectorOne fairCoin hd X hX]
    exact hSharp

end CF.P01

end
