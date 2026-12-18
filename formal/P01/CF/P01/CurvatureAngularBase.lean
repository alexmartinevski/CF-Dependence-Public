import CF.P01.ContinuousBranch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# P01 A8: exact angular estimates for the curvature package

This module formalizes the complete source lemma `lem:angular` on
`0 < θ < π/2`.  The sharp global estimate `V < θ/4` is proved by a finite
differential argument; no Euler product, numerical certificate, or weakened
constant is used.
-/

namespace CF.P01.Curvature

open Set Filter
open scoped Topology

noncomputable def angularL (θ : ℝ) : ℝ := -Real.log (Real.cos θ)
noncomputable def angularB (θ : ℝ) : ℝ := angularL θ / θ
noncomputable def angularY (θ : ℝ) : ℝ :=
  Real.sin θ - angularB θ * Real.cos θ
noncomputable def angularA (θ : ℝ) : ℝ :=
  θ * Real.sin θ - Real.cos θ * angularL θ
noncomputable def angularA1 (θ : ℝ) : ℝ :=
  θ * Real.cos θ + Real.sin θ * angularL θ
noncomputable def angularA2 (θ : ℝ) : ℝ :=
  Real.cos θ * (1 + angularL θ) + Real.sin θ * Real.tan θ - θ * Real.sin θ
noncomputable def angularA3 (θ : ℝ) : ℝ :=
  Real.sin θ * (Real.tan θ ^ 2 - angularL θ) +
    Real.cos θ * (Real.tan θ - θ)
noncomputable def angularM (θ : ℝ) : ℝ := θ * angularA2 θ - angularA1 θ
noncomputable def angularK (θ : ℝ) : ℝ := θ * angularA1 θ - 2 * angularA θ
noncomputable def angularH (θ : ℝ) : ℝ := angularA θ / θ ^ 2
noncomputable def angularU (θ : ℝ) : ℝ := θ * angularH θ ^ 2
noncomputable def angularV (θ : ℝ) : ℝ := angularB θ ^ 2 / Real.tan θ
noncomputable def angularG (θ : ℝ) : ℝ := θ * Real.tan θ - 2 * angularL θ
noncomputable def angularRho (θ : ℝ) : ℝ := Real.sin θ - θ * Real.cos θ
noncomputable def angularF (θ : ℝ) : ℝ :=
  θ ^ 2 + θ * Real.sin θ * Real.cos θ - 2 * Real.sin θ ^ 2
noncomputable def angularF1 (θ : ℝ) : ℝ :=
  2 * θ + Real.sin θ * Real.cos θ +
    θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
    4 * Real.sin θ * Real.cos θ
noncomputable def angularQ (θ : ℝ) : ℝ :=
  θ * Real.tan θ - 4 * angularB θ ^ 2

theorem cos_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθh : θ < Real.pi / 2) :
    0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθh⟩

theorem tan_pos {θ : ℝ} (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθh

theorem sin_pos {θ : ℝ} (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [hθh, Real.pi_pos])

theorem hasDerivAt_angularL (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularL (Real.tan θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).log hc).neg
  change HasDerivAt (- fun x => Real.log (Real.cos x)) (Real.tan θ) θ
  convert h using 1
  rw [Real.tan_eq_sin_div_cos]
  ring

theorem hasDerivAt_angularB (θ : ℝ) (hθ : θ ≠ 0)
    (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularB
      ((θ * Real.tan θ - angularL θ) / θ ^ 2) θ := by
  have h := (hasDerivAt_angularL θ hc).div (hasDerivAt_id θ) hθ
  simp only [id_eq, mul_one] at h
  change HasDerivAt angularB _ θ
  apply h.congr_deriv
  ring

theorem hasDerivAt_angularG (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularG
      ((θ - Real.sin θ * Real.cos θ) / Real.cos θ ^ 2) θ := by
  have h := (hasDerivAt_id θ).mul (Real.hasDerivAt_tan hc) |>.sub
    ((hasDerivAt_angularL θ hc).const_mul 2)
  change HasDerivAt angularG _ θ
  apply h.congr_deriv
  dsimp [angularG]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  ring

theorem theta_sub_sin_mul_cos_pos {θ : ℝ}
    (hθ : 0 < θ) : 0 < θ - Real.sin θ * Real.cos θ := by
  have hs := Real.sin_lt (show 0 < 2 * θ by positivity)
  rw [Real.sin_two_mul] at hs
  linarith

theorem angularG_deriv_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    0 < deriv angularG θ := by
  have hc := cos_pos hθ.le hθh
  rw [(hasDerivAt_angularG θ hc.ne').deriv]
  exact div_pos (theta_sub_sin_mul_cos_pos hθ) (sq_pos_of_pos hc)

theorem angularG_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularG θ := by
  have hmono : StrictMonoOn angularG (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x hx
      have hc := cos_pos (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hθh)
      exact (hasDerivAt_angularG x hc.ne').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      exact angularG_deriv_pos hxi.1 (lt_trans hxi.2 hθh)
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [angularG, angularL] using h

/-- The logarithmic angular quotient is strictly below half the tangent. -/
theorem angularB_lt_half_tan {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    angularB θ < Real.tan θ / 2 := by
  have hg := angularG_pos hθ hθh
  rw [angularB, div_lt_iff₀ hθ]
  dsimp [angularG] at hg
  nlinarith

theorem tan_sq_sub_L_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    0 < Real.tan θ ^ 2 - angularL θ := by
  have hb := angularB_lt_half_tan hθ hθh
  have ht := Real.lt_tan hθ hθh
  have htp := tan_pos hθ hθh
  have hL : 2 * angularL θ < θ * Real.tan θ := by
    rw [angularB] at hb
    have := (div_lt_iff₀ hθ).mp hb
    nlinarith
  have hprod : 0 < Real.tan θ * (2 * Real.tan θ - θ) :=
    mul_pos htp (by nlinarith)
  nlinarith

theorem hasDerivAt_angularA (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularA (angularA1 θ) θ := by
  have h := (hasDerivAt_id θ).mul (Real.hasDerivAt_sin θ) |>.sub
    ((Real.hasDerivAt_cos θ).mul (hasDerivAt_angularL θ hc))
  change HasDerivAt angularA _ θ
  apply h.congr_deriv
  dsimp [angularA, angularA1]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  ring

theorem hasDerivAt_angularA1 (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularA1 (angularA2 θ) θ := by
  have h := (hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ) |>.add
    ((Real.hasDerivAt_sin θ).mul (hasDerivAt_angularL θ hc))
  change HasDerivAt angularA1 _ θ
  apply h.congr_deriv
  dsimp [angularA1, angularA2]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  ring

theorem hasDerivAt_angularA2 (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularA2 (angularA3 θ) θ := by
  have h := (Real.hasDerivAt_cos θ).mul
      ((hasDerivAt_const θ 1).add (hasDerivAt_angularL θ hc)) |>.add
    ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_tan hc)) |>.sub
    ((hasDerivAt_id θ).mul (Real.hasDerivAt_sin θ))
  change HasDerivAt angularA2 _ θ
  apply h.congr_deriv
  dsimp [angularA2, angularA3]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  have htrig := congrArg (fun x : ℝ => Real.sin θ * x)
    (Real.sin_sq_add_cos_sq θ)
  ring_nf at htrig ⊢
  linarith

theorem angularA3_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularA3 θ := by
  have hs := sin_pos hθ hθh
  have hc := cos_pos hθ.le hθh
  have h1 := tan_sq_sub_L_pos hθ hθh
  have h2 := Real.lt_tan hθ hθh
  dsimp [angularA3]
  exact add_pos (mul_pos hs h1) (mul_pos hc (sub_pos.mpr h2))

theorem angularA2_gt_one {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 1 < angularA2 θ := by
  have hmono : StrictMonoOn angularA2 (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x hx
      have hc := cos_pos (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hθh)
      exact (hasDerivAt_angularA2 x hc.ne').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_angularA2 x
        (cos_pos hxi.1.le (lt_trans hxi.2 hθh)).ne').deriv]
      exact angularA3_pos hxi.1 (lt_trans hxi.2 hθh)
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [angularA2, angularL] using h

theorem hasDerivAt_A1_sub_id (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt (fun x => angularA1 x - x) (angularA2 θ - 1) θ :=
  (hasDerivAt_angularA1 θ hc).sub (hasDerivAt_id θ)

theorem angularA1_gt_theta {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : θ < angularA1 θ := by
  let f : ℝ → ℝ := fun x => angularA1 x - x
  have hmono : StrictMonoOn f (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x hx
      have hc := cos_pos (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hθh)
      exact (hasDerivAt_A1_sub_id x hc.ne').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_A1_sub_id x
        (cos_pos hxi.1.le (lt_trans hxi.2 hθh)).ne').deriv]
      linarith [angularA2_gt_one hxi.1 (lt_trans hxi.2 hθh)]
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [f, angularA1, angularL] using h

theorem hasDerivAt_A_sub_half_sq (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt (fun x => angularA x - x ^ 2 / 2) (angularA1 θ - θ) θ := by
  have hsq0 := ((hasDerivAt_id θ).pow 2).div_const 2
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) θ θ := by
    convert hsq0 using 1
    · ext x
      simp only [Pi.pow_apply, id_eq]
    · norm_num
  exact (hasDerivAt_angularA θ hc).sub hsq

theorem angularA_gt_half_sq {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : θ ^ 2 / 2 < angularA θ := by
  let f : ℝ → ℝ := fun x => angularA x - x ^ 2 / 2
  have hmono : StrictMonoOn f (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x hx
      have hc := cos_pos (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hθh)
      exact (hasDerivAt_A_sub_half_sq x hc.ne').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_A_sub_half_sq x
        (cos_pos hxi.1.le (lt_trans hxi.2 hθh)).ne').deriv]
      linarith [angularA1_gt_theta hxi.1 (lt_trans hxi.2 hθh)]
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [f, angularA, angularL] using h

/-- The source definitions `y/theta` and `A/theta^2` agree away from zero. -/
theorem angularA_eq_theta_mul_Y {θ : ℝ} (hθ : θ ≠ 0) :
    angularA θ = θ * angularY θ := by
  dsimp [angularA, angularY, angularB]
  field_simp [hθ]

theorem angularY_eq_theta_mul_H {θ : ℝ} (hθ : θ ≠ 0) :
    angularY θ = θ * angularH θ := by
  rw [angularH, angularA_eq_theta_mul_Y hθ]
  field_simp [hθ]

/-- The source function `h` is strictly above one half. -/
theorem angularH_gt_half {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    1 / 2 < angularH θ := by
  have hA := angularA_gt_half_sq hθ hθh
  rw [angularH]
  apply (lt_div_iff₀ (sq_pos_of_pos hθ)).2
  nlinarith

theorem hasDerivAt_angularM (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularM (θ * angularA3 θ) θ := by
  have h := (hasDerivAt_id θ).mul (hasDerivAt_angularA2 θ hc) |>.sub
    (hasDerivAt_angularA1 θ hc)
  change HasDerivAt angularM _ θ
  apply h.congr_deriv
  dsimp [angularM]
  ring

theorem angularM_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularM θ := by
  have hmono : StrictMonoOn angularM (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x hx
      have hc := cos_pos (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hθh)
      exact (hasDerivAt_angularM x hc.ne').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_angularM x
        (cos_pos hxi.1.le (lt_trans hxi.2 hθh)).ne').deriv]
      exact mul_pos hxi.1 (angularA3_pos hxi.1 (lt_trans hxi.2 hθh))
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [angularM, angularA1, angularA2, angularL] using h

theorem hasDerivAt_angularK (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularK (angularM θ) θ := by
  have h := (hasDerivAt_id θ).mul (hasDerivAt_angularA1 θ hc) |>.sub
    ((hasDerivAt_angularA θ hc).const_mul 2)
  change HasDerivAt angularK _ θ
  apply h.congr_deriv
  dsimp [angularK, angularM]
  ring

theorem angularK_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularK θ := by
  have hmono : StrictMonoOn angularK (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x hx
      have hc := cos_pos (by linarith [hx.1]) (lt_of_le_of_lt hx.2 hθh)
      exact (hasDerivAt_angularK x hc.ne').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_angularK x
        (cos_pos hxi.1.le (lt_trans hxi.2 hθh)).ne').deriv]
      exact angularM_pos hxi.1 (lt_trans hxi.2 hθh)
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [angularK, angularA, angularA1, angularL] using h

theorem hasDerivAt_angularH (θ : ℝ) (hθ : θ ≠ 0)
    (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularH (angularK θ / θ ^ 3) θ := by
  have hden := (hasDerivAt_id θ).pow 2
  have h := (hasDerivAt_angularA θ hc).div hden (pow_ne_zero 2 hθ)
  change HasDerivAt angularH _ θ
  apply h.congr_deriv
  dsimp [angularH, angularK]
  field_simp [hθ]

/-- The source angular function `h` has strictly positive derivative. -/
theorem angularH_deriv_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    0 < deriv angularH θ := by
  have hc := cos_pos hθ.le hθh
  rw [(hasDerivAt_angularH θ hθ.ne' hc.ne').deriv]
  exact div_pos (angularK_pos hθ hθh) (pow_pos hθ 3)

/-- The angular function `h` is strictly increasing on the full source interval. -/
theorem strictMonoOn_angularH :
    StrictMonoOn angularH (Set.Ioo 0 (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) (Real.pi / 2))
  · intro θ hθ
    exact (hasDerivAt_angularH θ hθ.1.ne'
      (cos_pos hθ.1.le hθ.2).ne').continuousAt.continuousWithinAt
  · intro θ hθ
    have hθi : θ ∈ Set.Ioo 0 (Real.pi / 2) := by
      simpa only [interior_Ioo] using hθ
    exact angularH_deriv_pos hθi.1 hθi.2

theorem hasDerivAt_angularU (θ : ℝ) (hθ : θ ≠ 0)
    (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularU
      (angularH θ ^ 2 + 2 * θ * angularH θ * (angularK θ / θ ^ 3)) θ := by
  have hh := hasDerivAt_angularH θ hθ hc
  have h := (hasDerivAt_id θ).mul (hh.pow 2)
  change HasDerivAt angularU _ θ
  apply h.congr_deriv
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, pow_one, one_mul]
  ring

/-- The derivative of `U` is strictly above the sharp quarter bound. -/
theorem angularU_deriv_gt_quarter {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    1 / 4 < deriv angularU θ := by
  have hc := cos_pos hθ.le hθh
  rw [(hasDerivAt_angularU θ hθ.ne' hc.ne').deriv]
  have hh := angularH_gt_half hθ hθh
  have hhp : 0 < angularH θ := by linarith
  have hk := angularK_pos hθ hθh
  have hterm : 0 < 2 * θ * angularH θ * (angularK θ / θ ^ 3) := by
    positivity
  nlinarith [sq_nonneg (angularH θ - 1 / 2)]

end CF.P01.Curvature
