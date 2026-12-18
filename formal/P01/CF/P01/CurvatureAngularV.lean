import CF.P01.CurvatureAngularBase

namespace CF.P01.Curvature

open Set Filter
open scoped Topology

theorem hasDerivAt_angularRho (θ : ℝ) :
    HasDerivAt angularRho (θ * Real.sin θ) θ := by
  have h := (Real.hasDerivAt_sin θ).sub
    ((hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ))
  change HasDerivAt angularRho _ θ
  apply h.congr_deriv
  dsimp [angularRho]
  ring

theorem angularRho_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularRho θ := by
  have hmono : StrictMonoOn angularRho (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x _
      exact (hasDerivAt_angularRho x).continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_angularRho x).deriv]
      exact mul_pos hxi.1 (sin_pos hxi.1 (lt_trans hxi.2 hθh))
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [angularRho] using h

theorem hasDerivAt_angularF (θ : ℝ) :
    HasDerivAt angularF (angularF1 θ) θ := by
  have h := ((hasDerivAt_id θ).pow 2).add
      (((hasDerivAt_id θ).mul (Real.hasDerivAt_sin θ)).mul
        (Real.hasDerivAt_cos θ)) |>.sub
      ((Real.hasDerivAt_sin θ).pow 2 |>.const_mul 2)
  change HasDerivAt angularF _ θ
  apply h.congr_deriv
  dsimp [angularF, angularF1]
  ring

theorem hasDerivAt_angularF1 (θ : ℝ) :
    HasDerivAt angularF1 (4 * Real.sin θ * angularRho θ) θ := by
  have h := (hasDerivAt_id θ).const_mul 2 |>.add
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)) |>.add
      ((hasDerivAt_id θ).mul
        (((Real.hasDerivAt_cos θ).pow 2).sub ((Real.hasDerivAt_sin θ).pow 2))) |>.sub
      (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).const_mul 4)
  change HasDerivAt angularF1 (4 * Real.sin θ * angularRho θ) θ
  convert h using 1
  · funext x
    simp only [angularF1, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.pow_apply, id_eq]
    ring
  · dsimp [angularRho]
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem angularF1_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularF1 θ := by
  have hmono : StrictMonoOn angularF1 (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x _
      exact (hasDerivAt_angularF1 x).continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_angularF1 x).deriv]
      exact mul_pos (mul_pos (by norm_num) (sin_pos hxi.1 (lt_trans hxi.2 hθh)))
        (angularRho_pos hxi.1 (lt_trans hxi.2 hθh))
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [angularF1] using h

theorem angularF_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularF θ := by
  have hmono : StrictMonoOn angularF (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) θ)
    · intro x _
      exact (hasDerivAt_angularF x).continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 θ := by simpa only [interior_Icc] using hx
      rw [(hasDerivAt_angularF x).deriv]
      exact angularF1_pos hxi.1 (lt_trans hxi.2 hθh)
  have h := hmono ⟨le_rfl, hθ.le⟩ ⟨hθ.le, le_rfl⟩ hθ
  simpa [angularF] using h

theorem hasDerivAt_angularQ (θ : ℝ) (hθ : θ ≠ 0)
    (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularQ
      (Real.tan θ + θ / Real.cos θ ^ 2 -
        8 * angularB θ * (Real.tan θ - angularB θ) / θ) θ := by
  have hb := hasDerivAt_angularB θ hθ hc
  have h := (hasDerivAt_id θ).mul (Real.hasDerivAt_tan hc) |>.sub
    ((hb.pow 2).const_mul 4)
  have hLb : angularL θ = θ * angularB θ := by
    dsimp [angularB]
    field_simp [hθ]
  change HasDerivAt angularQ _ θ
  apply h.congr_deriv
  dsimp [angularQ]
  field_simp [hθ]
  rw [hLb]
  ring

theorem angularQ_deriv_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    0 < deriv angularQ θ := by
  have hc := cos_pos hθ.le hθh
  rw [(hasDerivAt_angularQ θ hθ.ne' hc.ne').deriv]
  have hsquare : 0 ≤ (2 * angularB θ - Real.tan θ) ^ 2 := sq_nonneg _
  have hbt : 4 * angularB θ * (Real.tan θ - angularB θ) ≤ Real.tan θ ^ 2 := by
    nlinarith
  have hf := angularF_pos hθ hθh
  have hid :
      Real.tan θ + θ / Real.cos θ ^ 2 - 2 * Real.tan θ ^ 2 / θ =
        angularF θ / (θ * Real.cos θ ^ 2) := by
    dsimp [angularF]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hθ.ne', hc.ne']
    ring
  have hlower :
      angularF θ / (θ * Real.cos θ ^ 2) ≤
        Real.tan θ + θ / Real.cos θ ^ 2 -
          8 * angularB θ * (Real.tan θ - angularB θ) / θ := by
    rw [← hid]
    have h8 :
        8 * angularB θ * (Real.tan θ - angularB θ) ≤ 2 * Real.tan θ ^ 2 := by
      nlinarith [hbt]
    have hdiv := (div_le_div_iff_of_pos_right hθ).2 h8
    nlinarith
  exact lt_of_lt_of_le (div_pos hf (mul_pos hθ (sq_pos_of_pos hc))) hlower

/-- Exact derivative of `V`, arranged in the sign-useful source form. -/
theorem hasDerivAt_angularV (θ : ℝ) (hθ : θ ≠ 0)
    (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0) :
    HasDerivAt angularV
      ((2 * angularB θ * (Real.tan θ - angularB θ) * Real.cos θ ^ 2 / θ -
          angularV θ) / (Real.sin θ * Real.cos θ)) θ := by
  have hb := hasDerivAt_angularB θ hθ hc
  have ht : Real.tan θ ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hs hc
  have h := (hb.pow 2).div (Real.hasDerivAt_tan hc) ht
  change HasDerivAt angularV _ θ
  apply h.congr_deriv
  dsimp [angularV, angularB]
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hθ, hs, hc]

/-- Multiplying the exact derivative by `sin theta cos theta` isolates a
nonnegative correction to `-V`. -/
theorem angularV_deriv_identity {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    Real.sin θ * Real.cos θ * deriv angularV θ =
      2 * angularB θ * (Real.tan θ - angularB θ) * Real.cos θ ^ 2 / θ -
        angularV θ := by
  have hs := sin_pos hθ hθh
  have hc := cos_pos hθ.le hθh
  rw [(hasDerivAt_angularV θ hθ.ne' hs.ne' hc.ne').deriv]
  field_simp [hs.ne', hc.ne']

theorem angularB_tendsto_zero_right :
    Tendsto angularB (𝓝[>] 0) (𝓝 0) := by
  have h := (hasDerivAt_angularL 0 (by simp)).tendsto_slope_zero_right
  have h' :
      Tendsto (fun t : ℝ => t⁻¹ * -Real.log (Real.cos t))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.tan_zero, angularL, Real.cos_zero, Real.log_one,
      zero_add, sub_zero, smul_eq_mul, neg_zero] using h
  have heq : angularB =
      (fun t : ℝ => t⁻¹ * -Real.log (Real.cos t)) := by
    funext t
    dsimp [angularB, angularL]
    ring
  rw [heq]
  exact h'

theorem angularQ_tendsto_zero_right :
    Tendsto angularQ (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto Real.tan (𝓝 0) (𝓝 0) := by
    simpa using
      (Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0)).continuousAt.tendsto
  have ht : Tendsto Real.tan (𝓝[>] 0) (𝓝 0) :=
    ht0.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun θ : ℝ => θ * Real.tan θ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul ht
  have hb := angularB_tendsto_zero_right
  have hb2 : Tendsto (fun θ => 4 * angularB θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    convert tendsto_const_nhds.mul (hb.pow 2) using 1 <;> norm_num
  change Tendsto (fun θ : ℝ => θ * Real.tan θ - 4 * angularB θ ^ 2)
    (𝓝[>] 0) (𝓝 0)
  simpa only [sub_zero] using hprod.sub hb2

theorem angularQ_pos {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) : 0 < angularQ θ := by
  have hmono : StrictMonoOn angularQ (Set.Ioo 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) (Real.pi / 2))
    · intro x hx
      exact (hasDerivAt_angularQ x hx.1.ne'
        (cos_pos hx.1.le hx.2).ne').continuousAt.continuousWithinAt
    · intro x hx
      have hxi : x ∈ Set.Ioo 0 (Real.pi / 2) := by
        simpa only [interior_Ioo] using hx
      exact angularQ_deriv_pos hxi.1 hxi.2
  have hlim := angularQ_tendsto_zero_right
  have hθdom : θ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hθ, hθh⟩
  have hnonneg : 0 ≤ angularQ θ := by
    by_contra hn
    have hneg : angularQ θ < 0 := lt_of_not_ge hn
    have hq : ∀ᶠ x in 𝓝[>] 0, angularQ θ < angularQ x :=
      hlim.eventually (Ioi_mem_nhds hneg)
    have hxlt : ∀ᶠ x in 𝓝[>] 0, x < θ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hθ)
    have hev : ∀ᶠ x in 𝓝[>] 0,
        x ∈ Set.Ioo 0 θ ∧ angularQ θ < angularQ x := by
      filter_upwards [self_mem_nhdsWithin, hq, hxlt] with x hx0 hqx hxθ
      exact ⟨⟨hx0, hxθ⟩, hqx⟩
    obtain ⟨x, hx, hqx⟩ := hev.exists
    have hxd : x ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hx.1, lt_trans hx.2 hθh⟩
    have hm := hmono hxd hθdom hx.2
    exact (lt_asymm hqx hm)
  by_contra hn
  have hle : angularQ θ ≤ 0 := le_of_not_gt hn
  have heq : angularQ θ = 0 := le_antisymm hle hnonneg
  let x : ℝ := θ / 2
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hxθ : x < θ := by dsimp [x]; linarith
  have hxd : x ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hx0, lt_trans hxθ hθh⟩
  have hqx : angularQ x < 0 := by
    have hm := hmono hxd hθdom hxθ
    rwa [heq] at hm
  have hq : ∀ᶠ y in 𝓝[>] 0, angularQ x < angularQ y :=
    hlim.eventually (Ioi_mem_nhds hqx)
  have hylt : ∀ᶠ y in 𝓝[>] 0, y < x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx0)
  have hev : ∀ᶠ y in 𝓝[>] 0,
      y ∈ Set.Ioo 0 x ∧ angularQ x < angularQ y := by
    filter_upwards [self_mem_nhdsWithin, hq, hylt] with y hy0 hxy hyx
    exact ⟨⟨hy0, hyx⟩, hxy⟩
  obtain ⟨y, hy, hxy⟩ := hev.exists
  have hyd : y ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hy.1, lt_trans hy.2 hxd.2⟩
  have hm := hmono hyd hxd hy.2
  exact (lt_asymm hxy hm)

/-- The second sharp angular estimate, with the exact coefficient `1/4`. -/
theorem angularV_lt_quarter_theta {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    angularV θ < θ / 4 := by
  have hq := angularQ_pos hθ hθh
  have ht := tan_pos hθ hθh
  rw [angularV, div_lt_iff₀ ht]
  dsimp [angularQ] at hq
  nlinarith

/-- Complete source angular package. -/
theorem source_angular_package {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ < Real.pi / 2) :
    1 / 2 < angularH θ ∧
    0 < deriv angularH θ ∧
    1 / 4 < deriv angularU θ ∧
    angularV θ < θ / 4 ∧
    angularB θ ≤ Real.tan θ / 2 := by
  exact ⟨angularH_gt_half hθ hθh,
    angularH_deriv_pos hθ hθh,
    angularU_deriv_gt_quarter hθ hθh,
    angularV_lt_quarter_theta hθ hθh,
    (angularB_lt_half_tan hθ hθh).le⟩

end CF.P01.Curvature

#print axioms CF.P01.Curvature.angularH_gt_half
#print axioms CF.P01.Curvature.angularH_deriv_pos
#print axioms CF.P01.Curvature.angularU_deriv_gt_quarter
#print axioms CF.P01.Curvature.angularB_lt_half_tan
#print axioms CF.P01.Curvature.angularV_lt_quarter_theta
#print axioms CF.P01.Curvature.source_angular_package
