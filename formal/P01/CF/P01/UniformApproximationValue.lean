import CF.P01.UniformApproximationCoercivity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# P01 A12: the uniform trial-value error

Uniform angular coercivity puts the objective below its tangent minus a
quadratic. Completing the square retains the source coefficient `pi^6/4`.
-/

namespace CF.P01.UniformApproximation

open Set
open CF.P01.ContinuousBranch

/-- A finite analytic quadratic tangent bound, derived twice from the
mean-value theorem. All derivative hypotheses include the endpoints. -/
theorem quadratic_tangent_bound {f f' f'' : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hcurv : ∀ x ∈ Icc a b, f'' x ≤ -k) :
    f b - f a ≤ f' a * (b - a) - k / 2 * (b - a) ^ 2 := by
  have hfp : ∀ x ∈ Icc a b, f' x - f' a ≤ -k * (x - a) := by
    intro x hx
    apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
      (f := f')
      (fun y hy => (hf' y hy).continuousAt.continuousWithinAt)
      (fun y hy =>
        (hf' y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hf' y (interior_subset hy)).deriv]
        exact hcurv y (interior_subset hy))
      a ⟨le_rfl, hab⟩ x hx hx.1
  let q : ℝ → ℝ := fun x =>
    f x - f a - f' a * (x - a) + k / 2 * (x - a) ^ 2
  have hq : ∀ x ∈ Icc a b,
      HasDerivAt q (f' x - f' a + k * (x - a)) x := by
    intro x hx
    have h := (((hf x hx).sub_const (f a)).sub
      (((hasDerivAt_id x).sub_const a).const_mul (f' a))).add
      ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (k / 2))
    change HasDerivAt q _ x at h
    apply h.congr_deriv
    simp only [id_eq]
    ring
  have hanti : AntitoneOn q (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro x hx
      exact (hq x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hq x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hq x (interior_subset hx)).deriv]
      linarith [hfp x (interior_subset hx)]
  have h := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [q] at h
  nlinarith

theorem trial_gain_le_quadratic {d : ℕ} (hd : 4 ≤ d) :
    constant (d : ℝ) - trialConstant d ≤
      trialSlope d * (angle (d : ℝ) - trialAngle d) -
        (d : ℝ) ^ 2 / 4 * (angle (d : ℝ) - trialAngle d) ^ 2 := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hp0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hab := (trialAngle_lt_angle (show 3 ≤ d by omega)).le
  have hmem : ∀ t ∈ Icc (trialAngle d) (angle (d : ℝ)),
      t ∈ Icc (trialAngle d) (Real.pi / (d : ℝ)) := by
    intro t ht
    exact ⟨ht.1, le_trans ht.2 (angle_spec hp).1.2.le⟩
  have hc : ∀ t ∈ Icc (trialAngle d) (angle (d : ℝ)), 0 < Real.cos t := by
    intro t ht
    exact cos_pos_on_domain hp
      ⟨le_trans (trialAngle_pos (by omega)).le ht.1, (hmem t ht).2⟩
  have hf : ∀ t ∈ Icc (trialAngle d) (angle (d : ℝ)),
      HasDerivAt (value (d : ℝ)) ((d : ℝ) * equation (d : ℝ) t) t := by
    intro t ht
    exact hasDerivAt_value (d : ℝ) t (hc t ht)
  have hf' : ∀ t ∈ Icc (trialAngle d) (angle (d : ℝ)),
      HasDerivAt (fun x => (d : ℝ) * equation (d : ℝ) x)
        ((d : ℝ) * deriv (equation (d : ℝ)) t) t := by
    intro t ht
    exact ((hasDerivAt_equation (d : ℝ) t (hc t ht)).differentiableAt.hasDerivAt).const_mul _
  have hcurv : ∀ t ∈ Icc (trialAngle d) (angle (d : ℝ)),
      (d : ℝ) * deriv (equation (d : ℝ)) t ≤ -((d : ℝ) ^ 2 / 2) := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left
      (equation_deriv_lt_neg_half hd (hmem t ht)).le hp0.le
    nlinarith
  have h := quadratic_tangent_bound (f := value (d : ℝ))
    (f' := fun t => (d : ℝ) * equation (d : ℝ) t)
    (f'' := fun t => (d : ℝ) * deriv (equation (d : ℝ)) t)
    (k := (d : ℝ) ^ 2 / 2) hab hf hf' hcurv
  rw [value_trialAngle] at h
  change value (d : ℝ) (angle (d : ℝ)) - trialConstant d ≤ _
  unfold trialSlope
  nlinarith [h]

/-- Completing the square has no optimizer or existence hypothesis. -/
theorem quadratic_expression_le_square {p s h : ℝ} (hp : p ≠ 0) :
    s * h - p ^ 2 / 4 * h ^ 2 ≤ s ^ 2 / p ^ 2 := by
  have hid : s ^ 2 / p ^ 2 - (s * h - p ^ 2 / 4 * h ^ 2) =
      (p * h / 2 - s / p) ^ 2 := by
    field_simp [hp] <;> ring
  have hnonneg := sq_nonneg (p * h / 2 - s / p)
  rw [← hid] at hnonneg
  linarith

theorem trial_gain_le_slope_square {d : ℕ} (hd : 4 ≤ d) :
    constant (d : ℝ) - trialConstant d ≤ trialSlope d ^ 2 / (d : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact (trial_gain_le_quadratic hd).trans (quadratic_expression_le_square hp.ne')

theorem trial_gain_le_pi_sixth {d : ℕ} (hd : 4 ≤ d) :
    constant (d : ℝ) - trialConstant d ≤ Real.pi ^ 6 / (4 * (d : ℝ) ^ 4) := by
  have hp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs0 : 0 ≤ trialSlope d := (trialSlope_pos (by omega)).le
  have hs := (trialSlope_lt_pi_cube hd).le
  have hb : 0 ≤ Real.pi ^ 3 / (2 * (d : ℝ)) := by positivity
  have hsquare : trialSlope d ^ 2 ≤ (Real.pi ^ 3 / (2 * (d : ℝ))) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg hb hs0)
    nlinarith
  calc
    constant (d : ℝ) - trialConstant d ≤ trialSlope d ^ 2 / (d : ℝ) ^ 2 :=
      trial_gain_le_slope_square hd
    _ ≤ (Real.pi ^ 3 / (2 * (d : ℝ))) ^ 2 / (d : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsquare (sq_nonneg (d : ℝ))
    _ = Real.pi ^ 6 / (4 * (d : ℝ) ^ 4) := by
      field_simp [hp.ne'] <;> ring

theorem source_uniform_value {d : ℕ} (hd : 4 ≤ d) :
    0 < constant (d : ℝ) - trialConstant d ∧
      constant (d : ℝ) - trialConstant d ≤ Real.pi ^ 6 / (4 * (d : ℝ) ^ 4) :=
  ⟨sub_pos.mpr (trialConstant_lt_constant (by omega)), trial_gain_le_pi_sixth hd⟩

end CF.P01.UniformApproximation

#print axioms CF.P01.UniformApproximation.quadratic_tangent_bound
#print axioms CF.P01.UniformApproximation.source_uniform_value
