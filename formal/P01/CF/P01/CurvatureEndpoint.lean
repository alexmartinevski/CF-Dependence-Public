import CF.P01.CurvatureSmallPDerivative
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# P01 A10: the direct endpoint limit at p down to two

The optimizer cosine is squeezed by the exact elementary estimate
`0 < cos(theta_p) < pi * (p-2)`.  This yields the source limit
`Psi(p) -> 2` without a compactness subsequence and without numerical input.
-/

namespace CF.P01.Curvature

open Set Filter
open scoped Topology
open CF.P01.ContinuousBranch

/-- Direct source squeeze for the optimizer cosine on the small-p branch. -/
theorem cos_angle_lt_pi_mul_sub_two {p : ℝ}
    (hp : 2 < p) (hp3 : p < 3) :
    Real.cos (angle p) < Real.pi * (p - 2) := by
  let θ := angle p
  let s := Real.sin θ
  let c := Real.cos θ
  have hθ : 0 < θ := by dsimp [θ]; exact angle_pos hp
  have hθh : θ < Real.pi / 2 := by dsimp [θ]; exact angle_lt_half_pi hp
  have hs : 0 < s := by dsimp [s, θ]; exact branch_sin_pos hp
  have hc : 0 < c := by dsimp [c, θ]; exact branch_cos_pos hp
  have hc1 : c < 1 := by
    dsimp [c, θ]
    exact cos_lt_one_on_interior hp (angle_spec hp).1
  have hpow : c ^ (p - 1) < c := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt hc hc1
        (by linarith : (1 : ℝ) < p - 1)
  have hstat : Real.sin (p * θ) = s * c ^ (p - 1) := by
    dsimp [θ, s, c]
    exact stationary_angle hp
  have hgap : s * c < Real.sin (2 * θ) - Real.sin (p * θ) := by
    rw [Real.sin_two_mul, hstat]
    have hm := mul_lt_mul_of_pos_left hpow hs
    nlinarith
  have hlip := Real.abs_sin_sub_sin_le (2 * θ) (p * θ)
  have harg : |2 * θ - p * θ| = (p - 2) * θ := by
    rw [abs_of_nonpos]
    · ring
    · have hpos : 0 < (p - 2) * θ :=
        mul_pos (sub_pos.mpr hp) hθ
      nlinarith
  have hupper : Real.sin (2 * θ) - Real.sin (p * θ) ≤ (p - 2) * θ := by
    calc
      Real.sin (2 * θ) - Real.sin (p * θ) =
          |Real.sin (2 * θ) - Real.sin (p * θ)| :=
        (abs_of_pos (lt_trans (mul_pos hs hc) hgap)).symm
      _ ≤ |2 * θ - p * θ| := hlip
      _ = (p - 2) * θ := harg
  have hs_half : (1 : ℝ) / 2 < s :=
    lt_trans (by norm_num : (1 : ℝ) / 2 < 4 / 5)
      (by dsimp [s, θ]; exact four_fifths_lt_sin_angle hp hp3)
  have hc_half : c / 2 < s * c := by
    nlinarith [mul_lt_mul_of_pos_right hs_half hc]
  have hθbound : (p - 2) * θ < (p - 2) * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left hθh (by linarith)
  change c < Real.pi * (p - 2)
  nlinarith

/-- The optimizer cosine tends to zero from the right at p=2. -/
theorem cos_angle_tendsto_two_right :
    Tendsto (fun p : ℝ => Real.cos (angle p)) (𝓝[>] 2) (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (branch_cos_pos hp).le
  · have hnear0 : ∀ᶠ p : ℝ in 𝓝 2, p < 3 :=
      Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)
    have hnear : ∀ᶠ p : ℝ in 𝓝[>] 2, p < 3 :=
      hnear0.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with p hp hp3
    exact (cos_angle_lt_pi_mul_sub_two hp hp3).le
  · have hid : Tendsto (fun p : ℝ => p) (𝓝[>] 2) (𝓝 2) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have htwo : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 2) (𝓝 2) :=
      tendsto_const_nhds
    have hsub : Tendsto (fun p : ℝ => p - 2) (𝓝[>] 2) (𝓝 0) := by
      simpa using hid.sub htwo
    have h := hsub.const_mul Real.pi
    convert h using 1 <;> ring

/-- The optimizer angle tends to pi/2 at the lower endpoint. -/
theorem angle_tendsto_two_right :
    Tendsto angle (𝓝[>] 2) (𝓝 (Real.pi / 2)) := by
  have h := Real.continuous_arccos.continuousAt.tendsto.comp
    cos_angle_tendsto_two_right
  have heq :
      (fun p : ℝ => Real.arccos (Real.cos (angle p))) =ᶠ[𝓝[>] 2] angle := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact Real.arccos_cos (angle_pos hp).le
      (by linarith [angle_lt_half_pi hp, Real.pi_pos])
  simpa only [Real.arccos_zero] using h.congr' heq

/-- The phase deficit tends to zero at the lower endpoint. -/
theorem delta_tendsto_two_right :
    Tendsto delta (𝓝[>] 2) (𝓝 0) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 2) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpi : Tendsto (fun _ : ℝ => Real.pi) (𝓝[>] 2) (𝓝 Real.pi) :=
    tendsto_const_nhds
  have hmul := hp.mul angle_tendsto_two_right
  have h := hpi.sub hmul
  change Tendsto (fun p : ℝ => Real.pi - p * angle p) (𝓝[>] 2) (𝓝 0)
  convert h using 1 <;> ring

/-- The entropy remainder of the optimizer cosine tends to zero. -/
theorem negMulLog_cos_angle_tendsto_two_right :
    Tendsto (fun p : ℝ => Real.negMulLog (Real.cos (angle p)))
      (𝓝[>] 2) (𝓝 0) := by
  have h := Real.continuous_negMulLog.continuousAt.tendsto.comp
    cos_angle_tendsto_two_right
  simpa only [Function.comp_def, Real.negMulLog_zero] using h

/-- The source product `b(theta_p) cos(theta_p)` tends to zero. -/
theorem angularB_mul_cos_tendsto_two_right :
    Tendsto (fun p : ℝ => angularB (angle p) * Real.cos (angle p))
      (𝓝[>] 2) (𝓝 0) := by
  have hraw := negMulLog_cos_angle_tendsto_two_right.div
    angle_tendsto_two_right (by positivity : Real.pi / 2 ≠ 0)
  have hquot :
      Tendsto (fun p : ℝ => Real.negMulLog (Real.cos (angle p)) / angle p)
        (𝓝[>] 2) (𝓝 0) := by
    change Tendsto (fun p : ℝ => Real.negMulLog (Real.cos (angle p)) / angle p)
      (𝓝[>] 2) (𝓝 (0 / (Real.pi / 2))) at hraw
    simpa using hraw
  refine hquot.congr' ?_
  filter_upwards with p
  dsimp [angularB, angularL, Real.negMulLog]
  ring

/-- The angular source variable `y(theta_p)` tends to one. -/
theorem angularY_tendsto_two_right :
    Tendsto (fun p : ℝ => angularY (angle p)) (𝓝[>] 2) (𝓝 1) := by
  have hsin := Real.continuous_sin.continuousAt.tendsto.comp
    angle_tendsto_two_right
  have h := hsin.sub angularB_mul_cos_tendsto_two_right
  simpa [angularY, Function.comp_apply] using h

/-- The second algebraic term in `Psi` vanishes at p=2. -/
theorem curvaturePsi_second_tendsto_two_right :
    Tendsto
      (fun p : ℝ => Real.cos (angle p) ^ p / Real.cos (delta p) *
        angularB (angle p) ^ 2)
      (𝓝[>] 2) (𝓝 0) := by
  let g : ℝ → ℝ := fun p =>
    (Real.negMulLog (Real.cos (angle p)) / angle p) ^ 2 /
      Real.cos (delta p)
  have hbaseRaw := negMulLog_cos_angle_tendsto_two_right.div
    angle_tendsto_two_right (by positivity : Real.pi / 2 ≠ 0)
  have hbase :
      Tendsto (fun p : ℝ => Real.negMulLog (Real.cos (angle p)) / angle p)
        (𝓝[>] 2) (𝓝 0) := by
    change Tendsto (fun p : ℝ => Real.negMulLog (Real.cos (angle p)) / angle p)
      (𝓝[>] 2) (𝓝 (0 / (Real.pi / 2))) at hbaseRaw
    simpa using hbaseRaw
  have hnum :
      Tendsto
        (fun p : ℝ => (Real.negMulLog (Real.cos (angle p)) / angle p) ^ 2)
        (𝓝[>] 2) (𝓝 0) := by
    simpa using hbase.pow 2
  have hdenRaw := Real.continuous_cos.continuousAt.tendsto.comp
    delta_tendsto_two_right
  have hden :
      Tendsto (fun p : ℝ => Real.cos (delta p)) (𝓝[>] 2) (𝓝 1) := by
    change Tendsto (fun p : ℝ => Real.cos (delta p))
      (𝓝[>] 2) (𝓝 (Real.cos 0)) at hdenRaw
    simpa using hdenRaw
  have hg : Tendsto g (𝓝[>] 2) (𝓝 0) := by
    have hraw := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    change Tendsto
      (fun p : ℝ =>
        (Real.negMulLog (Real.cos (angle p)) / angle p) ^ 2 /
          Real.cos (delta p))
      (𝓝[>] 2) (𝓝 (0 / 1)) at hraw
    simpa [g] using hraw
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hc := branch_cos_pos hp
    have hd := delta_cos_pos hp
    positivity
  · have hnear0 : ∀ᶠ p : ℝ in 𝓝 2, p < 3 :=
      Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)
    have hnear : ∀ᶠ p : ℝ in 𝓝[>] 2, p < 3 :=
      hnear0.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnear] with p hp hp3
    have ht := angle_pos hp
    have hc := branch_cos_pos hp
    have hc1 := cos_lt_one_on_interior hp (angle_spec hp).1
    have hd := delta_cos_pos hp
    have hpow : Real.cos (angle p) ^ p ≤ Real.cos (angle p) ^ 2 := by
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_ge hc hc1.le hp.le
    have hb2 : 0 ≤ angularB (angle p) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hpow hb2
    have hdiv := div_le_div_of_nonneg_right hmul hd.le
    calc
      Real.cos (angle p) ^ p / Real.cos (delta p) *
          angularB (angle p) ^ 2 =
        (Real.cos (angle p) ^ p * angularB (angle p) ^ 2) /
          Real.cos (delta p) := by ring
      _ ≤ (Real.cos (angle p) ^ 2 * angularB (angle p) ^ 2) /
          Real.cos (delta p) := hdiv
      _ = (Real.negMulLog (Real.cos (angle p)) / angle p) ^ 2 /
          Real.cos (delta p) := by
        dsimp [angularB, angularL, Real.negMulLog]
        field_simp [ht.ne']
  · exact hg

/-- The first algebraic term in `Psi` tends to two. -/
theorem curvaturePsi_first_tendsto_two_right :
    Tendsto (fun p : ℝ => p * angularY (angle p) ^ 2)
      (𝓝[>] 2) (𝓝 2) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 2) (𝓝 2) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  convert hp.mul (angularY_tendsto_two_right.pow 2) using 1 <;> norm_num

/-- Exact source endpoint limit of the curvature test. -/
theorem curvaturePsi_tendsto_two_right :
    Tendsto curvaturePsi (𝓝[>] 2) (𝓝 2) := by
  have hsum :
      Tendsto
        (fun p : ℝ =>
          p * angularY (angle p) ^ 2 +
            Real.cos (angle p) ^ p / Real.cos (delta p) *
              angularB (angle p) ^ 2)
        (𝓝[>] 2) (𝓝 2) := by
    simpa using curvaturePsi_first_tendsto_two_right.add
      curvaturePsi_second_tendsto_two_right
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [curvaturePsi_eq_algebraic hp]
  rfl

end CF.P01.Curvature

#print axioms CF.P01.Curvature.cos_angle_lt_pi_mul_sub_two
#print axioms CF.P01.Curvature.curvaturePsi_tendsto_two_right
