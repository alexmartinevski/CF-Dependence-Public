import CF.P01.CurvatureAngular

/-!
# P01 A8: exact scalar curvature formula

This module differentiates the accepted A5 envelope along its unique analytic
stationary branch and proves the exact source formula.  The sign is not proved
in isolation: all positive prefactors, both forms of `Psi`, and the explicit
Schur-complement denominator are retained.
-/

namespace CF.P01.Curvature

open Set Filter
open scoped Topology
open CF.P01.ContinuousBranch

noncomputable def curvatureD (p : ℝ) : ℝ :=
  p * Real.cos (delta p) + Real.cos (angle p) ^ p -
    (p - 1) * Real.cos (angle p) ^ p * Real.tan (angle p) ^ 2

noncomputable def curvaturePsi (p : ℝ) : ℝ :=
  (Real.pi - delta p) * angularU (angle p) +
    Real.tan (delta p) * angularV (angle p)

noncomputable def curvaturePsiAlgebraic (p : ℝ) : ℝ :=
  p * angularY (angle p) ^ 2 +
    Real.cos (angle p) ^ p / Real.cos (delta p) * angularB (angle p) ^ 2

noncomputable def curvatureFpp (p : ℝ) : ℝ :=
  Real.cos (angle p) ^ p * angularL (angle p) ^ 2 -
    angle p ^ 2 * Real.cos (delta p)

noncomputable def curvatureSlope (p : ℝ) : ℝ :=
  parameterSlope p (angle p)

noncomputable def curvatureSchur (p : ℝ) : ℝ :=
  curvatureFpp p + p * curvatureSlope p ^ 2 / curvatureD p

noncomputable def envelopePrime (p : ℝ) : ℝ :=
  Real.cos (angle p) ^ p * Real.log (Real.cos (angle p)) +
    angle p * Real.sin (p * angle p)

theorem branch_cos_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.cos (angle p) :=
  cos_pos_on_domain hp ⟨(angle_pos hp).le, (angle_spec hp).1.2.le⟩

theorem branch_sin_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.sin (angle p) := sin_pos_on_interior hp (angle_spec hp).1

theorem delta_cos_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.cos (delta p) := by
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [delta_pos hp, Real.pi_pos],
      lt_trans (delta_lt_sixth_pi hp) (by linarith [Real.pi_pos])⟩

theorem cos_p_angle_eq_neg_cos_delta {p : ℝ} :
    Real.cos (p * angle p) = -Real.cos (delta p) := by
  simp only [delta, Real.cos_pi_sub]
  ring

/-- The explicit denominator is the negative angular derivative of the
stationarity equation. -/
theorem equation_deriv_eq_neg_curvatureD {p : ℝ} (hp : 2 < p) :
    deriv (equation p) (angle p) = -curvatureD p := by
  have hc := branch_cos_pos hp
  rw [(hasDerivAt_equation p (angle p) hc).deriv]
  have h1 : Real.cos (angle p) ^ (p - 1) =
      Real.cos (angle p) ^ p / Real.cos (angle p) := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  have h2 : Real.cos (angle p) ^ (p - 2) =
      Real.cos (angle p) ^ p / Real.cos (angle p) ^ 2 := by
    rw [Real.rpow_sub hc, Real.rpow_two]
  rw [cos_p_angle_eq_neg_cos_delta, h1, h2]
  dsimp [curvatureD]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc.ne']
  ring

/-- Positivity of the source denominator is exactly A5 nondegeneracy. -/
theorem curvatureD_pos {p : ℝ} (hp : 2 < p) : 0 < curvatureD p := by
  have h := equation_deriv_angle_neg hp
  rw [equation_deriv_eq_neg_curvatureD hp] at h
  linarith

theorem angularU_eq_Y_sq_div {θ : ℝ} (hθ : θ ≠ 0) :
    angularU θ = angularY θ ^ 2 / θ := by
  rw [angularU, angularH, angularA_eq_theta_mul_Y hθ]
  field_simp [hθ]

theorem tan_delta_div_tan_angle {p : ℝ} (hp : 2 < p) :
    Real.tan (delta p) / Real.tan (angle p) =
      Real.cos (angle p) ^ p / Real.cos (delta p) := by
  have hs := branch_sin_pos hp
  have hc := branch_cos_pos hp
  have hd := delta_cos_pos hp
  have hpow : Real.cos (angle p) ^ (p - 1) =
      Real.cos (angle p) ^ p / Real.cos (angle p) := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, sin_delta hp, hpow]
  field_simp [hs.ne', hc.ne', hd.ne']

/-- The geometric and algebraic expressions for `Psi` agree exactly. -/
theorem curvaturePsi_eq_algebraic {p : ℝ} (hp : 2 < p) :
    curvaturePsi p = curvaturePsiAlgebraic p := by
  have ht := angle_pos hp
  have hta : 0 < Real.tan (angle p) :=
    tan_pos ht (angle_lt_half_pi hp)
  have hu := angularU_eq_Y_sq_div ht.ne'
  have htan := tan_delta_div_tan_angle hp
  have hpi : Real.pi - delta p = p * angle p := by
    dsimp [delta]
    ring
  rw [curvaturePsi, curvaturePsiAlgebraic, hpi, hu, angularV]
  calc
    p * angle p * (angularY (angle p) ^ 2 / angle p) +
        Real.tan (delta p) *
          (angularB (angle p) ^ 2 / Real.tan (angle p)) =
      p * angularY (angle p) ^ 2 +
        (Real.tan (delta p) / Real.tan (angle p)) *
          angularB (angle p) ^ 2 := by
            field_simp [ht.ne', hta.ne']
    _ = p * angularY (angle p) ^ 2 +
        Real.cos (angle p) ^ p / Real.cos (delta p) *
          angularB (angle p) ^ 2 := by rw [htan]

/-- The A5 envelope derivative also has the unsimplified partial-derivative
form, which is the stable input for one more differentiation. -/
theorem deriv_constant_eq_envelopePrime {p : ℝ} (hp : 2 < p) :
    deriv constant p = envelopePrime p := by
  have hc := branch_cos_pos hp
  rw [(hasDerivAt_constant hp).deriv]
  dsimp [envelopePrime]
  rw [stationary_angle hp, Real.tan_eq_sin_div_cos]
  have hpow : Real.cos (angle p) ^ (p - 1) =
      Real.cos (angle p) ^ p / Real.cos (angle p) := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  rw [hpow]
  field_simp [hc.ne']
  ring

/-- Exact mixed partial on the stationary branch. -/
theorem curvatureSlope_eq_algebraic {p : ℝ} (hp : 2 < p) :
    curvatureSlope p =
      Real.cos (angle p) ^ p * Real.tan (angle p) * angularL (angle p) -
        angle p * Real.cos (delta p) := by
  have hc := branch_cos_pos hp
  have hpow : Real.cos (angle p) ^ (p - 1) =
      Real.cos (angle p) ^ p / Real.cos (angle p) := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  dsimp [curvatureSlope, parameterSlope, angularL]
  rw [cos_p_angle_eq_neg_cos_delta, hpow, Real.tan_eq_sin_div_cos]
  field_simp [hc.ne']
  ring

theorem hasDerivAt_envelopePrime {p : ℝ} (hp : 2 < p) :
    HasDerivAt envelopePrime
      (curvatureFpp p + p * curvatureSlope p * deriv angle p) p := by
  have ha := ((contDiffAt_angle hp).differentiableAt (by simp)).hasDerivAt
  have hc := branch_cos_pos hp
  have hcp := ha.cos.rpow (hasDerivAt_id p) hc
  have hlog := ha.cos.log hc.ne'
  have harg := (hasDerivAt_id p).mul ha
  have h := (hcp.mul hlog).add (ha.mul harg.sin)
  change HasDerivAt envelopePrime _ p
  apply h.congr_deriv
  have hstat := stationary_angle hp
  have hpow : Real.cos (angle p) ^ (p - 1) =
      Real.cos (angle p) ^ p / Real.cos (angle p) := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  dsimp [envelopePrime, curvatureFpp, curvatureSlope, parameterSlope, angularL]
  rw [hstat, cos_p_angle_eq_neg_cos_delta, hpow]
  field_simp [hc.ne']
  ring

/-- The derivative of the accepted A5 first derivative is the standard
stationary-envelope Schur expression. -/
theorem hasDerivAt_constant_deriv {p : ℝ} (hp : 2 < p) :
    HasDerivAt (deriv constant)
      (curvatureFpp p + p * curvatureSlope p * deriv angle p) p := by
  have hev : deriv constant =ᶠ[𝓝 p] envelopePrime := by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact deriv_constant_eq_envelopePrime hq
  exact (hasDerivAt_envelopePrime hp).congr_of_eventuallyEq hev

/-- Exact implicit derivative in terms of the positive curvature denominator. -/
theorem deriv_angle_eq_slope_div_D {p : ℝ} (hp : 2 < p) :
    deriv angle p = curvatureSlope p / curvatureD p := by
  rw [deriv_angle_eq hp, equation_deriv_eq_neg_curvatureD hp]
  dsimp [curvatureSlope]
  field_simp [(curvatureD_pos hp).ne']

/-- The second derivative equals the Schur complement before its final
factorization. -/
theorem constant_second_deriv_eq_schur {p : ℝ} (hp : 2 < p) :
    deriv (deriv constant) p = curvatureSchur p := by
  rw [(hasDerivAt_constant_deriv hp).deriv, deriv_angle_eq_slope_div_D hp]
  dsimp [curvatureSchur]
  field_simp [(curvatureD_pos hp).ne']

/-- Algebraic factorization of the stationary Schur complement. -/
theorem curvatureSchur_factorization {p : ℝ} (hp : 2 < p) :
    curvatureSchur p =
      Real.cos (angle p) ^ p * Real.cos (delta p) * angle p ^ 2 /
        (Real.cos (angle p) ^ 2 * curvatureD p) *
          (curvaturePsiAlgebraic p - 1) := by
  have ht := angle_pos hp
  have hc := branch_cos_pos hp
  have hd := delta_cos_pos hp
  have hD := curvatureD_pos hp
  have hsin2 : Real.sin (angle p) ^ 2 = 1 - Real.cos (angle p) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (angle p)]
  unfold curvatureSchur
  rw [curvatureSlope_eq_algebraic hp]
  dsimp [curvatureFpp, curvaturePsiAlgebraic,
    angularY, angularB, angularL]
  field_simp [ht.ne', hc.ne', hd.ne', hD.ne']
  dsimp [curvatureD]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc.ne']
  ring_nf
  rw [hsin2]
  ring

/-- Exact source curvature formula. -/
theorem constant_second_deriv_formula {p : ℝ} (hp : 2 < p) :
    deriv (deriv constant) p =
      Real.cos (angle p) ^ p * Real.cos (delta p) * angle p ^ 2 /
        (Real.cos (angle p) ^ 2 * curvatureD p) *
          (curvaturePsi p - 1) := by
  rw [constant_second_deriv_eq_schur hp, curvatureSchur_factorization hp,
    curvaturePsi_eq_algebraic hp]

/-- The second derivative and `Psi-1` have exactly the same strict signs. -/
theorem constant_second_deriv_sign_iff {p : ℝ} (hp : 2 < p) :
    (0 < deriv (deriv constant) p ↔ 1 < curvaturePsi p) ∧
    (deriv (deriv constant) p < 0 ↔ curvaturePsi p < 1) ∧
    (deriv (deriv constant) p = 0 ↔ curvaturePsi p = 1) := by
  have hc := branch_cos_pos hp
  have hd := delta_cos_pos hp
  have ht := angle_pos hp
  have hD := curvatureD_pos hp
  let K : ℝ := Real.cos (angle p) ^ p * Real.cos (delta p) * angle p ^ 2 /
    (Real.cos (angle p) ^ 2 * curvatureD p)
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hformula : deriv (deriv constant) p = K * (curvaturePsi p - 1) := by
    simpa only [K] using constant_second_deriv_formula hp
  rw [hformula]
  constructor
  · constructor
    · intro hpos
      by_contra hn
      have hnonpos : curvaturePsi p - 1 ≤ 0 := by linarith
      have : K * (curvaturePsi p - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le hnonpos
      linarith
    · intro hpsi
      exact mul_pos hK (sub_pos.mpr hpsi)
  constructor
  · constructor
    · intro hneg
      by_contra hn
      have hnonneg : 0 ≤ curvaturePsi p - 1 := sub_nonneg.mpr (le_of_not_gt hn)
      have : 0 ≤ K * (curvaturePsi p - 1) := mul_nonneg hK.le hnonneg
      linarith
    · intro hpsi
      exact mul_neg_of_pos_of_neg hK (sub_neg.mpr hpsi)
  · constructor
    · intro hzero
      have hz : K * (curvaturePsi p - 1) = 0 := hzero
      rcases mul_eq_zero.mp hz with hK0 | hpsi
      · exact False.elim (hK.ne' hK0)
      · linarith
    · intro hpsi
      rw [hpsi]
      ring

/-- Complete source curvature proposition. -/
theorem source_curvature_package {p : ℝ} (hp : 2 < p) :
    curvatureD p > 0 ∧
    curvaturePsi p = curvaturePsiAlgebraic p ∧
    deriv (deriv constant) p =
      Real.cos (angle p) ^ p * Real.cos (delta p) * angle p ^ 2 /
        (Real.cos (angle p) ^ 2 * curvatureD p) *
          (curvaturePsi p - 1) ∧
    ((0 < deriv (deriv constant) p ↔ 1 < curvaturePsi p) ∧
      (deriv (deriv constant) p < 0 ↔ curvaturePsi p < 1)) := by
  refine ⟨curvatureD_pos hp, curvaturePsi_eq_algebraic hp,
    constant_second_deriv_formula hp, ?_⟩
  exact ⟨(constant_second_deriv_sign_iff hp).1,
    (constant_second_deriv_sign_iff hp).2.1⟩

end CF.P01.Curvature

#print axioms CF.P01.Curvature.curvatureD_pos
#print axioms CF.P01.Curvature.curvaturePsi_eq_algebraic
#print axioms CF.P01.Curvature.constant_second_deriv_formula
#print axioms CF.P01.Curvature.constant_second_deriv_sign_iff
#print axioms CF.P01.Curvature.source_curvature_package
