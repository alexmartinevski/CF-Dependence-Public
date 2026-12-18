import CF.P01.CurvatureSmallPGeometry

/-!
# P01 A10: strict decrease of Psi on 2 < p < 3

The derivative is factored through the optimizer angle. The proof retains the
exact bounds `-p < ddelta/dtheta < 0` and finishes with `25*sqrt(7)>63`.
-/

namespace CF.P01.Curvature

open Set Filter
open scoped Topology
open CF.P01.ContinuousBranch

noncomputable def deltaSlope (p : ℝ) : ℝ := deriv delta p / deriv angle p

noncomputable def curvaturePsiThetaSlope (p : ℝ) : ℝ :=
  (Real.pi - delta p) * deriv angularU (angle p) +
    Real.tan (delta p) * deriv angularV (angle p) +
    deltaSlope p *
      (angularV (angle p) / Real.cos (delta p) ^ 2 - angularU (angle p))

theorem hasDerivAt_delta {p : ℝ} (hp : 2 < p) :
    HasDerivAt delta (-angle p - p * deriv angle p) p := by
  have ha := ((contDiffAt_angle hp).differentiableAt (by simp)).hasDerivAt
  have h := (hasDerivAt_const p Real.pi).sub ((hasDerivAt_id p).mul ha)
  change HasDerivAt ((fun _ : ℝ => Real.pi) - id * angle)
    (-angle p - p * deriv angle p) p
  convert h using 1 <;> simp [id_eq] <;> ring

theorem deriv_delta_eq {p : ℝ} (hp : 2 < p) :
    deriv delta p = -angle p - p * deriv angle p :=
  (hasDerivAt_delta hp).deriv

theorem deltaSlope_deriv_identity {p : ℝ} (hp : 2 < p) :
    deriv delta p = deriv angle p * deltaSlope p := by
  rw [deltaSlope]
  field_simp [(deriv_angle_neg hp).ne]

theorem deltaSlope_eq_neg_p_sub {p : ℝ} (hp : 2 < p) :
    deltaSlope p = -p - angle p / deriv angle p := by
  rw [deltaSlope, deriv_delta_eq hp]
  field_simp [(deriv_angle_neg hp).ne]
  ring

theorem neg_p_lt_deltaSlope {p : ℝ} (hp : 2 < p) :
    -p < deltaSlope p := by
  rw [deltaSlope_eq_neg_p_sub hp]
  have ha := angle_pos hp
  have had := deriv_angle_neg hp
  have hq : angle p / deriv angle p < 0 := div_neg_of_pos_of_neg ha had
  linarith

/-- The numerator in the logarithmic delta-slope formula is strictly negative. -/
theorem one_lt_p_sin_mul_angularY {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    1 < p * Real.sin (angle p) * angularY (angle p) := by
  have hpt : 5 * Real.pi / 6 < p * angle p := by
    have hd := delta_lt_sixth_pi hp
    dsimp [delta] at hd
    linarith
  have hs := four_fifths_lt_sin_angle hp hp3
  have hh := angularH_gt_half (angle_pos hp) (angle_lt_half_pi hp)
  have hpt0 : 0 < p * angle p := mul_pos (by linarith) (angle_pos hp)
  have h1 :
      (5 * Real.pi / 6) * (4 / 5 : ℝ) * (1 / 2 : ℝ) <
        (p * angle p) * Real.sin (angle p) * angularH (angle p) := by
    calc
      (5 * Real.pi / 6) * (4 / 5 : ℝ) * (1 / 2 : ℝ) <
          (p * angle p) * (4 / 5 : ℝ) * (1 / 2 : ℝ) := by
            exact mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_right hpt (by norm_num)) (by norm_num)
      _ < (p * angle p) * Real.sin (angle p) * (1 / 2 : ℝ) := by
            exact mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left hs hpt0) (by norm_num)
      _ < (p * angle p) * Real.sin (angle p) * angularH (angle p) := by
            exact mul_lt_mul_of_pos_left hh
              (mul_pos hpt0 (branch_sin_pos hp))
  have hpi : 1 < Real.pi / 3 := by nlinarith [Real.pi_gt_three]
  rw [angularY_eq_theta_mul_H (angle_pos hp).ne']
  nlinarith

/-- The phase deficit increases with p, hence its slope with respect to theta
is negative because theta decreases. -/
theorem deriv_delta_pos {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    0 < deriv delta p := by
  have ht := angle_pos hp
  have hc := branch_cos_pos hp
  have hD := curvatureD_pos hp
  have hpsi : 1 - p * Real.sin (angle p) * angularY (angle p) < 0 := by
    linarith [one_lt_p_sin_mul_angularY hp hp3]
  have hnum :
      -angle p * curvatureD p - p * curvatureSlope p =
        (-angle p * Real.cos (angle p) ^ p / Real.cos (angle p) ^ 2) *
          (1 - p * Real.sin (angle p) * angularY (angle p)) := by
    rw [curvatureSlope_eq_algebraic hp]
    dsimp [curvatureD, angularY, angularB, angularL]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ht.ne', hc.ne']
    have hscaled := congrArg
      (fun z : ℝ => angle p * Real.cos (angle p) ^ p * z)
      (Real.sin_sq_add_cos_sq (angle p))
    ring_nf at hscaled ⊢
    linarith
  have hpow : 0 < Real.cos (angle p) ^ p := Real.rpow_pos_of_pos hc p
  have hcoef :
      -angle p * Real.cos (angle p) ^ p / Real.cos (angle p) ^ 2 < 0 := by
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hpow)
      (sq_pos_of_pos hc)
  have hnpos : 0 < -angle p * curvatureD p - p * curvatureSlope p := by
    rw [hnum]
    exact mul_pos_of_neg_of_neg hcoef hpsi
  rw [deriv_delta_eq hp, deriv_angle_eq_slope_div_D hp]
  have heq :
      -angle p - p * (curvatureSlope p / curvatureD p) =
        (-angle p * curvatureD p - p * curvatureSlope p) / curvatureD p := by
    field_simp [hD.ne'] <;> ring
  rw [heq]
  exact div_pos hnpos hD

theorem deltaSlope_neg {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    deltaSlope p < 0 := by
  rw [deltaSlope]
  exact div_neg_of_pos_of_neg (deriv_delta_pos hp hp3) (deriv_angle_neg hp)

theorem angularV_nonneg {θ : ℝ} (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    0 ≤ angularV θ := by
  rw [angularV]
  exact div_nonneg (sq_nonneg _) (tan_pos hθ hθh).le

theorem angularU_gt_quarter_theta {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    θ / 4 < angularU θ := by
  have hh := angularH_gt_half hθ hθh
  have hh0 : 0 < angularH θ := by linarith
  rw [angularU]
  have hsq : (1 / 2 : ℝ) ^ 2 < angularH θ ^ 2 := by nlinarith
  nlinarith

/-- Exact lower derivative bound inherited from the V identity. -/
theorem angularV_deriv_ge_neg_div_sin_cos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    -angularV θ / (Real.sin θ * Real.cos θ) ≤ deriv angularV θ := by
  have hs := sin_pos hθ hθh
  have hc := cos_pos hθ.le hθh
  have hb : 0 ≤ angularB θ := by
    rw [angularB]
    have hL : 0 < angularL θ := by
      dsimp [angularL]
      have hcos1 : Real.cos θ < 1 := by
        simpa only [Real.cos_zero] using
          Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := θ)
            (by norm_num) (by linarith [hθh, Real.pi_pos]) hθ
      exact neg_pos.mpr (Real.log_neg hc hcos1)
    exact (div_pos hL hθ).le
  have htb : 0 ≤ Real.tan θ - angularB θ := by
    linarith [angularB_lt_half_tan hθ hθh, tan_pos hθ hθh]
  have hcorr :
      0 ≤ 2 * angularB θ * (Real.tan θ - angularB θ) *
          Real.cos θ ^ 2 / θ := by positivity
  have hid := angularV_deriv_identity hθ hθh
  apply (div_le_iff₀ (mul_pos hs hc)).2
  nlinarith

/-- The V-derivative contribution has the exact radical lower bound. -/
theorem tan_delta_mul_angularV_deriv_gt {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    -3 * angle p / (4 * Real.sqrt 7) <
      Real.tan (delta p) * deriv angularV (angle p) := by
  have ht := angle_pos hp
  have hs := branch_sin_pos hp
  have hc := branch_cos_pos hp
  have htanδ : 0 < Real.tan (delta p) :=
    tan_pos (delta_pos hp) (lt_trans (delta_lt_sixth_pi hp)
      (by linarith [Real.pi_pos]))
  have hV0 := angularV_nonneg ht (angle_lt_half_pi hp)
  have hV := angularV_lt_quarter_theta ht (angle_lt_half_pi hp)
  have hratio := tan_delta_div_sin_cos_le_three_div_sqrt_seven hp hp3
  have hder := angularV_deriv_ge_neg_div_sin_cos ht (angle_lt_half_pi hp)
  have hmul := mul_le_mul_of_nonneg_left hder htanδ.le
  have hAV :
      Real.tan (delta p) /
          (Real.sin (angle p) * Real.cos (angle p)) * angularV (angle p) <
        (3 / Real.sqrt 7) * (angle p / 4) := by
    calc
      _ ≤ (3 / Real.sqrt 7) * angularV (angle p) :=
        mul_le_mul_of_nonneg_right hratio hV0
      _ < (3 / Real.sqrt 7) * (angle p / 4) :=
        mul_lt_mul_of_pos_left hV (by positivity)
  have heq :
      Real.tan (delta p) *
          (-angularV (angle p) /
            (Real.sin (angle p) * Real.cos (angle p))) =
        -(Real.tan (delta p) /
          (Real.sin (angle p) * Real.cos (angle p)) * angularV (angle p)) := by ring
  rw [heq] at hmul
  have hneg :
      -(3 / Real.sqrt 7 * (angle p / 4)) <
        -(Real.tan (delta p) /
          (Real.sin (angle p) * Real.cos (angle p)) * angularV (angle p)) :=
    neg_lt_neg hAV
  have hnorm :
      -3 * angle p / (4 * Real.sqrt 7) =
        -(3 / Real.sqrt 7 * (angle p / 4)) := by ring
  rw [hnorm]
  exact hneg.trans_le hmul

/-- The coefficient multiplying deltaSlope is strictly below theta/14. -/
theorem sec_sq_mul_V_sub_U_lt_theta_div_fourteen {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    angularV (angle p) / Real.cos (delta p) ^ 2 - angularU (angle p) <
      angle p / 14 := by
  have ht := angle_pos hp
  have hd := delta_cos_pos hp
  have hV0 := angularV_nonneg ht (angle_lt_half_pi hp)
  have hV := angularV_lt_quarter_theta ht (angle_lt_half_pi hp)
  have hU := angularU_gt_quarter_theta ht (angle_lt_half_pi hp)
  have htan := tan_delta_sq_le_two_sevenths hp hp3
  have hsec : 1 / Real.cos (delta p) ^ 2 = 1 + Real.tan (delta p) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hd.ne']
    nlinarith [Real.sin_sq_add_cos_sq (delta p)]
  have hprod :
      Real.tan (delta p) ^ 2 * angularV (angle p) < angle p / 14 := by
    calc
      _ ≤ (2 / 7 : ℝ) * angularV (angle p) :=
        mul_le_mul_of_nonneg_right htan hV0
      _ < (2 / 7 : ℝ) * (angle p / 4) :=
        mul_lt_mul_of_pos_left hV (by norm_num)
      _ = angle p / 14 := by ring
  have hsecInv :
      (Real.cos (delta p) ^ 2)⁻¹ = 1 + Real.tan (delta p) ^ 2 := by
    simpa [one_div] using hsec
  rw [div_eq_mul_inv, hsecInv]
  ring_nf
  nlinarith

/-- The delta-slope contribution is bounded below uniformly in both signs of
the bracket. -/
theorem deltaSlope_mul_gap_gt {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    -p * angle p / 14 <
      deltaSlope p *
        (angularV (angle p) / Real.cos (delta p) ^ 2 - angularU (angle p)) := by
  let E := angularV (angle p) / Real.cos (delta p) ^ 2 - angularU (angle p)
  have hp0 : 0 < p := by linarith
  have ht := angle_pos hp
  have hE := sec_sq_mul_V_sub_U_lt_theta_div_fourteen hp hp3
  have hdsneg := deltaSlope_neg hp hp3
  have hdslow := neg_p_lt_deltaSlope hp
  rcases le_total E 0 with hEnonpos | hEpos
  · have hprod : 0 ≤ deltaSlope p * E :=
      mul_nonneg_of_nonpos_of_nonpos hdsneg.le hEnonpos
    dsimp [E] at hprod ⊢
    nlinarith [mul_pos hp0 ht]
  · have h1 : -p * E ≤ deltaSlope p * E :=
      mul_le_mul_of_nonneg_right hdslow.le hEpos
    have h2 : -p * angle p / 14 < -p * E := by
      have hm := mul_lt_mul_of_neg_left hE (neg_neg_of_pos hp0)
      nlinarith
    dsimp [E] at h1 h2 ⊢
    exact h2.trans_le h1

/-- Exact positive derivative of Psi with respect to the optimizer angle. -/
theorem curvaturePsiThetaSlope_pos {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    0 < curvaturePsiThetaSlope p := by
  have ht := angle_pos hp
  have hU := angularU_deriv_gt_quarter ht (angle_lt_half_pi hp)
  have hpiD : 5 * Real.pi / 6 < Real.pi - delta p := by
    linarith [delta_lt_sixth_pi hp]
  have hterm1 :
      (Real.pi - delta p) / 4 <
        (Real.pi - delta p) * deriv angularU (angle p) := by
    have hUinv : (4 : ℝ)⁻¹ < deriv angularU (angle p) := by
      simpa [one_div] using hU
    have hm := mul_lt_mul_of_pos_left hUinv
      (by linarith [delta_pos hp, Real.pi_pos] : 0 < Real.pi - delta p)
    simpa [div_eq_mul_inv] using hm
  have hterm2 := tan_delta_mul_angularV_deriv_gt hp hp3
  have hterm3 := deltaSlope_mul_gap_gt hp hp3
  have hpθ : p * angle p = Real.pi - delta p := by
    dsimp [delta]
    ring
  have hq : 0 < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  have hcoef : 0 < (25 / 168 : ℝ) - 3 / (8 * Real.sqrt 7) := by
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ (by positivity : 0 < 8 * Real.sqrt 7)
      (by norm_num : (0 : ℝ) < 168)).2
    nlinarith [twenty_five_sqrt_seven_gt_sixty_three]
  have hlower :
      0 < (Real.pi - delta p) / 4 -
          3 * angle p / (4 * Real.sqrt 7) - p * angle p / 14 := by
    have hθ := angle_lt_half_pi hp
    have hAraw := mul_lt_mul_of_pos_left hpiD
      (by norm_num : (0 : ℝ) < 5 / 28)
    have hA :
        25 * Real.pi / 168 <
          (5 / 28 : ℝ) * (Real.pi - delta p) := by
      nlinarith
    have hBraw := mul_lt_mul_of_pos_left hθ
      (by positivity : 0 < 3 / (4 * Real.sqrt 7))
    have hB :
        3 * angle p / (4 * Real.sqrt 7) <
          3 * Real.pi / (8 * Real.sqrt 7) := by
      convert hBraw using 1 <;> ring
    have hmain :
        Real.pi * ((25 / 168 : ℝ) - 3 / (8 * Real.sqrt 7)) <
          (5 / 28 : ℝ) * (Real.pi - delta p) -
            3 * angle p / (4 * Real.sqrt 7) := by
      calc
        _ = 25 * Real.pi / 168 - 3 * Real.pi / (8 * Real.sqrt 7) := by ring
        _ < (5 / 28 : ℝ) * (Real.pi - delta p) -
            3 * Real.pi / (8 * Real.sqrt 7) := sub_lt_sub_right hA _
        _ < (5 / 28 : ℝ) * (Real.pi - delta p) -
            3 * angle p / (4 * Real.sqrt 7) := sub_lt_sub_left hB _
    have hpositive : 0 <
        (5 / 28 : ℝ) * (Real.pi - delta p) -
          3 * angle p / (4 * Real.sqrt 7) :=
      (mul_pos Real.pi_pos hcoef).trans hmain
    rw [hpθ]
    nlinarith
  have hsum :
      (Real.pi - delta p) / 4 -
          3 * angle p / (4 * Real.sqrt 7) -
          p * angle p / 14 <
        (Real.pi - delta p) * deriv angularU (angle p) +
          Real.tan (delta p) * deriv angularV (angle p) +
          deltaSlope p *
            (angularV (angle p) / Real.cos (delta p) ^ 2 -
              angularU (angle p)) := by
    have h123 := add_lt_add (add_lt_add hterm1 hterm2) hterm3
    convert h123 using 1 <;> ring
  have hpos := lt_trans hlower hsum
  simpa only [curvaturePsiThetaSlope] using hpos

/-- Exact derivative factorization along the analytic stationary branch. -/
theorem hasDerivAt_curvaturePsi {p : ℝ} (hp : 2 < p) :
    HasDerivAt curvaturePsi
      (deriv angle p * curvaturePsiThetaSlope p) p := by
  have ha := ((contDiffAt_angle hp).differentiableAt (by simp)).hasDerivAt
  have hd := hasDerivAt_delta hp
  have ht := angle_pos hp
  have hc := branch_cos_pos hp
  have hcd := delta_cos_pos hp
  have hU := (hasDerivAt_angularU (angle p) ht.ne' hc.ne').comp p ha
  have hV := (hasDerivAt_angularV (angle p) ht.ne'
    (branch_sin_pos hp).ne' hc.ne').comp p ha
  have htan := (Real.hasDerivAt_tan hcd.ne').comp p hd
  have hleft := ((hasDerivAt_const p Real.pi).sub hd).mul hU
  have hright := htan.mul hV
  have h := hleft.add hright
  change HasDerivAt curvaturePsi _ p
  have hds :
      -angle p - p * deriv angle p = deriv angle p * deltaSlope p := by
    rw [← deriv_delta_eq hp]
    exact deltaSlope_deriv_identity hp
  have hUder :
      deriv angularU (angle p) =
        angularH (angle p) ^ 2 +
          2 * angle p * angularH (angle p) *
            (angularK (angle p) / angle p ^ 3) :=
    (hasDerivAt_angularU (angle p) ht.ne' hc.ne').deriv
  have hVder :
      deriv angularV (angle p) =
        (2 * angularB (angle p) *
              (Real.tan (angle p) - angularB (angle p)) *
              Real.cos (angle p) ^ 2 / angle p -
            angularV (angle p)) /
          (Real.sin (angle p) * Real.cos (angle p)) :=
    (hasDerivAt_angularV (angle p) ht.ne'
      (branch_sin_pos hp).ne' hc.ne').deriv
  convert h using 1
  · ext q
    rfl
  · dsimp [curvaturePsiThetaSlope]
    rw [hds, hUder, hVder]
    ring

/-- `Psi` is strictly decreasing throughout the whole interval `(2,3)`. -/
theorem curvaturePsi_deriv_neg {p : ℝ} (hp : 2 < p) (hp3 : p < 3) :
    deriv curvaturePsi p < 0 := by
  rw [(hasDerivAt_curvaturePsi hp).deriv]
  exact mul_neg_of_neg_of_pos (deriv_angle_neg hp)
    (curvaturePsiThetaSlope_pos hp hp3)

end CF.P01.Curvature

#print axioms CF.P01.Curvature.neg_p_lt_deltaSlope
#print axioms CF.P01.Curvature.deltaSlope_neg
#print axioms CF.P01.Curvature.curvaturePsiThetaSlope_pos
#print axioms CF.P01.Curvature.curvaturePsi_deriv_neg
