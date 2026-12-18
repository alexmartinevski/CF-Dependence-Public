import CF.P01.CurvatureNaturalAnalytic

/-!
# P01 A10: exclusion of the whole range p >= 3

The proof retains the exact natural estimates from the source and concludes
`Psi(p) < 1` without decimal localization or interval arithmetic.
-/

namespace CF.P01.Curvature

open Set
open CF.P01.ContinuousBranch

/-- Monotonicity of the accepted optimizer gives the p=3 angular envelope. -/
theorem angle_le_angle_three {p : ℝ} (hp : 2 < p) (hp3 : 3 ≤ p) :
    angle p ≤ angle 3 := by
  rcases hp3.eq_or_lt with rfl | h3p
  · exact le_rfl
  · exact (strictAntiOn_angle (show (3 : ℝ) ∈ Set.Ioi 2 by norm_num)
      (show p ∈ Set.Ioi 2 by exact hp) h3p).le

theorem angle_lt_one_of_three_le {p : ℝ} (hp : 2 < p) (hp3 : 3 ≤ p) :
    angle p < 1 :=
  lt_of_le_of_lt (angle_le_angle_three hp hp3) angle_three_lt_one

theorem angle_lt_pi_div_three_of_three_le {p : ℝ} (hp : 2 < p) (hp3 : 3 ≤ p) :
    angle p < Real.pi / 3 :=
  lt_of_le_of_lt (angle_le_angle_three hp hp3) angle_three_lt_pi_div_three

theorem angularH_angle_lt_pi_div_three {p : ℝ} (hp : 2 < p) (hp3 : 3 ≤ p) :
    angularH (angle p) < angularH (Real.pi / 3) := by
  exact strictMonoOn_angularH
    ⟨angle_pos hp, lt_trans (angle_lt_pi_div_three_of_three_le hp hp3)
      (by linarith [Real.pi_pos])⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (angle_lt_pi_div_three_of_three_le hp hp3)

theorem angularL_pi_div_three :
    angularL (Real.pi / 3) = Real.log 2 := by
  rw [angularL, Real.cos_pi_div_three]
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, Real.log_inv]
  ring

theorem angularH_pi_div_three :
    angularH (Real.pi / 3) =
      3 * Real.sqrt 3 / (2 * Real.pi) -
        9 * Real.log 2 / (2 * Real.pi ^ 2) := by
  rw [angularH, angularA, angularL_pi_div_three,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  field_simp [Real.pi_ne_zero]
  ring

/-- The exact natural bound for the angular contribution at pi/3. -/
theorem pi_mul_angularH_pi_div_three_sq_lt_sqrt_three_half :
    Real.pi * angularH (Real.pi / 3) ^ 2 < Real.sqrt 3 / 2 := by
  let q : ℝ := Real.sqrt 3
  let x : ℝ := 2 / (q * Real.pi)
  let A : ℝ := 3 * q / (2 * Real.pi)
  let R : ℝ := A * (1 - x)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq2 : q ^ 2 = 3 := by dsimp [q]; exact Real.sq_sqrt (by norm_num)
  have hq1 : 1 < q := by nlinarith
  have hden : 2 < q * Real.pi := by
    have hpq : Real.pi < q * Real.pi := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hq1 Real.pi_pos
    linarith [Real.pi_gt_three]
  have hden0 : 0 < q * Real.pi := lt_trans (by norm_num) hden
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact (div_le_one hden0).2 hden.le
  have hRformula : R = 3 * q / (2 * Real.pi) - 3 / Real.pi ^ 2 := by
    dsimp [R, A, x]
    field_simp [Real.pi_ne_zero, hq0.ne']
  have hcoeff : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hnum : 3 < 9 * Real.log 2 / 2 := by
    nlinarith [log_two_gt_two_thirds]
  have hdiv : 3 / Real.pi ^ 2 <
      (9 * Real.log 2 / 2) / Real.pi ^ 2 :=
    (div_lt_div_iff_of_pos_right hcoeff).2 hnum
  have hHltR : angularH (Real.pi / 3) < R := by
    rw [angularH_pi_div_three, hRformula]
    have heq : 9 * Real.log 2 / (2 * Real.pi ^ 2) =
        (9 * Real.log 2 / 2) / Real.pi ^ 2 := by ring
    rw [heq]
    linarith
  have hHpos : 0 < angularH (Real.pi / 3) := by
    linarith [angularH_gt_half (show 0 < Real.pi / 3 by positivity)
      (by linarith [Real.pi_pos] : Real.pi / 3 < Real.pi / 2)]
  have hRpos : 0 < R := lt_trans hHpos hHltR
  have hsq : angularH (Real.pi / 3) ^ 2 < R ^ 2 := by
    have hm : 0 < (R - angularH (Real.pi / 3)) *
        (R + angularH (Real.pi / 3)) :=
      mul_pos (sub_pos.mpr hHltR) (add_pos hRpos hHpos)
    nlinarith
  have hpiSq := mul_lt_mul_of_pos_left hsq Real.pi_pos
  have hrewrite : Real.pi * R ^ 2 =
      (27 * q / 8) * (x * (1 - x) ^ 2) := by
    dsimp [R, A, x]
    field_simp [Real.pi_ne_zero, hq0.ne']
    nlinarith
  have hpoly := mul_one_sub_sq_le_four_div_twenty_seven hx0 hx1
  have hmul := mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ 27 * q / 8 by positivity)
  have hcoef : (27 * q / 8) * (4 / 27) = q / 2 := by ring
  rw [hrewrite] at hpiSq
  rw [hcoef] at hmul
  exact hpiSq.trans_le hmul

/-- The first algebraic part of Psi is uniformly below sqrt(3)/2 for p>=3. -/
theorem curvaturePsi_first_lt_sqrt_three_half {p : ℝ}
    (hp : 2 < p) (hp3 : 3 ≤ p) :
    p * angularY (angle p) ^ 2 < Real.sqrt 3 / 2 := by
  have ht := angle_pos hp
  have ht1 := angle_lt_one_of_three_le hp hp3
  have hpθ : p * angle p < Real.pi := by
    have hd := delta_pos hp
    dsimp [delta] at hd
    linarith
  have hh := angularH_angle_lt_pi_div_three hp hp3
  have hhpos : 0 < angularH (angle p) := by
    linarith [angularH_gt_half ht (angle_lt_half_pi hp)]
  have hh3pos : 0 < angularH (Real.pi / 3) := lt_trans hhpos hh
  have hhsq : angularH (angle p) ^ 2 < angularH (Real.pi / 3) ^ 2 := by
    have hm : 0 < (angularH (Real.pi / 3) - angularH (angle p)) *
        (angularH (Real.pi / 3) + angularH (angle p)) :=
      mul_pos (sub_pos.mpr hh) (add_pos hh3pos hhpos)
    nlinarith
  have hbase : p * angle p ^ 2 < Real.pi := by
    calc
      p * angle p ^ 2 = (p * angle p) * angle p := by ring
      _ < Real.pi * angle p := mul_lt_mul_of_pos_right hpθ ht
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left ht1 Real.pi_pos
      _ = Real.pi := by ring
  rw [angularY_eq_theta_mul_H ht.ne']
  calc
    p * (angle p * angularH (angle p)) ^ 2 =
        (p * angle p ^ 2) * angularH (angle p) ^ 2 := by ring
    _ < Real.pi * angularH (angle p) ^ 2 :=
      mul_lt_mul_of_pos_right hbase (sq_pos_of_pos hhpos)
    _ < Real.pi * angularH (Real.pi / 3) ^ 2 :=
      mul_lt_mul_of_pos_left hhsq Real.pi_pos
    _ < Real.sqrt 3 / 2 := pi_mul_angularH_pi_div_three_sq_lt_sqrt_three_half

/-- The second algebraic part of Psi is at most one ninth for p>=3. -/
theorem curvaturePsi_second_le_ninth {p : ℝ}
    (hp : 2 < p) (hp3 : 3 ≤ p) :
    Real.cos (angle p) ^ p / Real.cos (delta p) * angularB (angle p) ^ 2 ≤
      1 / 9 := by
  let θ := angle p
  let c := Real.cos θ
  let s := Real.sin θ
  let d := Real.cos (delta p)
  let q := Real.sqrt 3
  have ht : 0 < θ := by dsimp [θ]; exact angle_pos hp
  have hc : 0 < c := by dsimp [c, θ]; exact branch_cos_pos hp
  have hc1 : c < 1 := by
    dsimp [c, θ]
    exact cos_lt_one_on_interior hp (angle_spec hp).1
  have hs : 0 < s := by dsimp [s, θ]; exact branch_sin_pos hp
  have hd : 0 < d := by dsimp [d]; exact delta_cos_pos hp
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q ^ 2 = 3 := by dsimp [q]; exact Real.sq_sqrt (by norm_num)
  have htan : 0 < Real.tan θ := tan_pos ht (by dsimp [θ]; exact angle_lt_half_pi hp)
  have hL : 0 < angularL θ := by
    dsimp [angularL, c, θ]
    exact neg_pos.mpr (Real.log_neg hc hc1)
  have hb : 0 < angularB θ := by
    dsimp [angularB]
    exact div_pos hL ht
  have hblt := angularB_lt_half_tan ht
    (by dsimp [θ]; exact angle_lt_half_pi hp)
  have hb2 : angularB θ ^ 2 ≤ (Real.tan θ / 2) ^ 2 := by
    have hm : 0 < (Real.tan θ / 2 - angularB θ) *
        (Real.tan θ / 2 + angularB θ) :=
      mul_pos (sub_pos.mpr hblt) (add_pos (by positivity) hb)
    nlinarith
  have hcoeff : 0 ≤ Real.cos θ ^ p / d := by positivity
  have hfirst := mul_le_mul_of_nonneg_left hb2 hcoeff
  have hpow : Real.cos θ ^ (p - 2) =
      Real.cos θ ^ p / Real.cos θ ^ 2 := by
    rw [Real.rpow_sub (by simpa [c] using hc), Real.rpow_two]
  have heq : Real.cos θ ^ p / d * (Real.tan θ / 2) ^ 2 =
      Real.cos θ ^ (p - 2) * Real.sin θ ^ 2 / (4 * d) := by
    rw [hpow, Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hd.ne'] <;> ring
  have hcpow : c ^ (p - 2) ≤ c := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hc hc1.le (by linarith [hp3] : 1 ≤ p - 2)
  have hcosδ : q / 2 < d := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (delta_pos hp).le
      (show Real.pi / 6 ≤ Real.pi by linarith [Real.pi_pos])
      (delta_lt_sixth_pi hp)
    dsimp [d, q]
    simpa only [Real.cos_pi_div_six] using h
  have hrec : 1 / (4 * d) ≤ 1 / (2 * q) := by
    have h4d : 0 < 4 * d := by positivity
    have h2q : 0 < 2 * q := by positivity
    apply (div_le_div_iff₀ h4d h2q).2
    nlinarith
  have hnum0 : 0 ≤ c * s ^ 2 := mul_nonneg hc.le (sq_nonneg s)
  have hmid : c ^ (p - 2) * s ^ 2 / (4 * d) ≤
      c * s ^ 2 / (2 * q) := by
    calc
      c ^ (p - 2) * s ^ 2 / (4 * d) ≤ c * s ^ 2 / (4 * d) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcpow (sq_nonneg s)) (by positivity)
      _ = (c * s ^ 2) * (1 / (4 * d)) := by ring
      _ ≤ (c * s ^ 2) * (1 / (2 * q)) :=
        mul_le_mul_of_nonneg_left hrec hnum0
      _ = c * s ^ 2 / (2 * q) := by ring
  have hcircle : s ^ 2 = 1 - c ^ 2 := by
    dsimp [s, c, θ]
    nlinarith [Real.sin_sq_add_cos_sq (angle p)]
  have hnat := c_mul_one_sub_sq_le_two_div_three_sqrt_three hc.le hc1.le
  have hlast : c * s ^ 2 / (2 * q) ≤ 1 / 9 := by
    rw [hcircle]
    have hm := div_le_div_of_nonneg_right hnat (by positivity : 0 ≤ 2 * q)
    have heq' : (2 / (3 * q)) / (2 * q) = (1 / 9 : ℝ) := by
      field_simp [hq.ne']
      nlinarith
    rw [heq'] at hm
    exact hm
  change Real.cos θ ^ p / d * angularB θ ^ 2 ≤ 1 / 9
  calc
    Real.cos θ ^ p / d * angularB θ ^ 2
        ≤ Real.cos θ ^ p / d * (Real.tan θ / 2) ^ 2 := hfirst
    _ = Real.cos θ ^ (p - 2) * Real.sin θ ^ 2 / (4 * d) := heq
    _ = c ^ (p - 2) * s ^ 2 / (4 * d) := by rfl
    _ ≤ c * s ^ 2 / (2 * q) := hmid
    _ ≤ 1 / 9 := hlast

/-- Entire curvature test is strictly below one on the full half-line p>=3. -/
theorem curvaturePsi_lt_one_of_three_le {p : ℝ}
    (hp : 2 < p) (hp3 : 3 ≤ p) : curvaturePsi p < 1 := by
  rw [curvaturePsi_eq_algebraic hp, curvaturePsiAlgebraic]
  have h1 := curvaturePsi_first_lt_sqrt_three_half hp hp3
  have h2 := curvaturePsi_second_le_ninth hp hp3
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le h1 h2)
    sqrt_three_half_add_ninth_lt_one.le

end CF.P01.Curvature

#print axioms CF.P01.Curvature.curvaturePsi_first_lt_sqrt_three_half
#print axioms CF.P01.Curvature.curvaturePsi_second_le_ninth
#print axioms CF.P01.Curvature.curvaturePsi_lt_one_of_three_le
