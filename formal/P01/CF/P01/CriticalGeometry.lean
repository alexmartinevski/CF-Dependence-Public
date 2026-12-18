import CF.P01.ContinuousBranch
import CF.P01.ChebyshevGlobalNorm

/-!
# P01 A12 — critical Chebyshev identities and every scalar maximizer

The unique first-interval stationary angle gives the two second-kind
Chebyshev identities. The strict endpoint gap then excludes every later
oscillation, and parity identifies the complete maximizing set on [-1,1].
All powers in the integer-dimensional statements have natural exponents.
-/

namespace CF.P01.CriticalGeometry

open Set

private theorem dimension_gt_two {d : ℕ} (hd : 3 ≤ d) : (2 : ℝ) < (d : ℝ) := by
  exact_mod_cast (show 2 < d by omega)

/-- The critical angle has strictly positive sine. -/
theorem critical_sin_pos {d : ℕ} (hd : 3 ≤ d) :
    0 < Real.sin (ContinuousBranch.angle (d : ℝ)) :=
  ContinuousBranch.sin_pos_on_interior (dimension_gt_two hd)
    (ContinuousBranch.angle_spec (dimension_gt_two hd)).1

/-- The positive representative of the two scalar maximizers lies in (0,1). -/
theorem critical_cos_mem_Ioo {d : ℕ} (hd : 3 ≤ d) :
    Real.cos (ContinuousBranch.angle (d : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
  have hp := dimension_gt_two hd
  have ha := (ContinuousBranch.angle_spec hp).1
  exact ⟨ContinuousBranch.cos_pos_on_domain hp ⟨ha.1.le, ha.2.le⟩,
    ContinuousBranch.cos_lt_one_on_interior hp ha⟩

/-- The selected angle attains the already established integer sharp constant. -/
theorem scalar_at_critical_angle {d : ℕ} (hd : 3 ≤ d) :
    scalarAngleValue d (ContinuousBranch.angle (d : ℝ)) = sharpScalarConstant d := by
  simpa only [ContinuousBranch.constant, ContinuousBranch.value_natCast] using
    ContinuousBranch.constant_natCast_of_three hd

/-- First critical Chebyshev identity: U_(d-1)(c_d) = c_d^(d-1). -/
theorem chebyshev_U_stationary {d : ℕ} (hd : 3 ≤ d) :
    (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval
        (Real.cos (ContinuousBranch.angle (d : ℝ))) =
      Real.cos (ContinuousBranch.angle (d : ℝ)) ^ (d - 1) := by
  let θ := ContinuousBranch.angle (d : ℝ)
  have hs : 0 < Real.sin θ := critical_sin_pos hd
  have hstation : Real.sin ((d : ℝ) * θ) =
      Real.sin θ * Real.cos θ ^ (d - 1) :=
    (ContinuousBranch.stability_scalar_inputs hd).2.2.2.1
  have hu : (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval (Real.cos θ) *
      Real.sin θ = Real.sin ((d : ℝ) * θ) := by
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel] using
      Polynomial.Chebyshev.U_real_cos θ ((d : ℤ) - 1)
  apply mul_right_cancel₀ hs.ne'
  calc
    (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval (Real.cos θ) * Real.sin θ =
        Real.sin ((d : ℝ) * θ) := hu
    _ = Real.cos θ ^ (d - 1) * Real.sin θ := by rw [hstation]; ring

/-- Second critical Chebyshev identity: C_d = U_(d-2)(c_d). -/
theorem sharp_constant_eq_chebyshev_U {d : ℕ} (hd : 3 ≤ d) :
    sharpScalarConstant d =
      (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 2)).eval
        (Real.cos (ContinuousBranch.angle (d : ℝ))) := by
  let θ := ContinuousBranch.angle (d : ℝ)
  have hs : 0 < Real.sin θ := critical_sin_pos hd
  have hstation : Real.sin ((d : ℝ) * θ) =
      Real.sin θ * Real.cos θ ^ (d - 1) :=
    (ContinuousBranch.stability_scalar_inputs hd).2.2.2.1
  have hpow : Real.cos θ ^ (d - 1) * Real.cos θ = Real.cos θ ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  have hu : (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 2)).eval (Real.cos θ) *
      Real.sin θ = Real.sin ((d : ℝ) * θ - θ) := by
    convert Polynomial.Chebyshev.U_real_cos θ ((d : ℤ) - 2) using 1
    congr 1
    push_cast
    ring
  apply mul_right_cancel₀ hs.ne'
  calc
    sharpScalarConstant d * Real.sin θ = scalarAngleValue d θ * Real.sin θ := by
      rw [scalar_at_critical_angle hd]
    _ = Real.sin ((d : ℝ) * θ - θ) := by
      rw [Real.sin_sub, hstation]
      dsimp [scalarAngleValue]
      rw [← hpow]
      ring
    _ = (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 2)).eval (Real.cos θ) * Real.sin θ :=
      hu.symm

/-- The later oscillations are strictly below the sharp constant, also at pi/d. -/
theorem scalar_later_abs_lt_sharp {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht0 : 0 ≤ t) (hthalf : t ≤ Real.pi / 2) (htlater : Real.pi / (d : ℝ) ≤ t) :
    |scalarAngleValue d t| < sharpScalarConstant d := by
  have hp := dimension_gt_two hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hπ0 : 0 ≤ Real.pi / (d : ℝ) := div_nonneg Real.pi_pos.le hdpos.le
  have htπ : t ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hthalf⟩
  have hcosOrder : Real.cos t ≤ Real.cos (Real.pi / (d : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hπ0 htπ htlater
  have hpow : Real.cos t ^ d ≤ Real.cos (Real.pi / (d : ℝ)) ^ d :=
    pow_le_pow_left₀ hcos0 hcosOrder d
  have hEndpoint : 1 + Real.cos (Real.pi / (d : ℝ)) ^ d < sharpScalarConstant d :=
    (ContinuousBranch.stability_scalar_inputs hd).2.2.2.2
  have hOne : 1 < sharpScalarConstant d := by
    simpa only [ContinuousBranch.constant_natCast_of_three hd] using
      ContinuousBranch.constant_gt_one hp
  have hLower : -1 ≤ scalarAngleValue d t := by
    dsimp [scalarAngleValue]
    nlinarith [pow_nonneg hcos0 d, Real.cos_le_one ((d : ℝ) * t)]
  have hUpper : scalarAngleValue d t ≤ 1 + Real.cos (Real.pi / (d : ℝ)) ^ d := by
    dsimp [scalarAngleValue]
    linarith [Real.neg_one_le_cos ((d : ℝ) * t)]
  exact abs_lt.mpr ⟨lt_of_lt_of_le (neg_lt_neg hOne) hLower, hUpper.trans_lt hEndpoint⟩

/-- On the nonnegative cosine half-interval, only the selected angle attains C_d. -/
theorem scalar_half_abs_eq_sharp_iff {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht0 : 0 ≤ t) (hthalf : t ≤ Real.pi / 2) :
    |scalarAngleValue d t| = sharpScalarConstant d ↔
      t = ContinuousBranch.angle (d : ℝ) := by
  have hp := dimension_gt_two hd
  constructor
  · intro he
    by_cases htfirst : t ≤ Real.pi / (d : ℝ)
    · rw [abs_of_nonneg (scalarAngleValue_nonneg (by omega) t ht0 htfirst)] at he
      apply (ContinuousBranch.value_eq_constant_iff hp ⟨ht0, htfirst⟩).mp
      simpa only [ContinuousBranch.value_natCast,
        ContinuousBranch.constant_natCast_of_three hd] using he
    · exact False.elim ((scalar_later_abs_lt_sharp hd ht0 hthalf
        (le_of_not_ge htfirst)).ne he)
  · rintro rfl
    rw [scalar_at_critical_angle hd]
    have hOne : 1 < sharpScalarConstant d := by
      simpa only [ContinuousBranch.constant_natCast_of_three hd] using
        ContinuousBranch.constant_gt_one hp
    exact abs_of_pos (by linarith)

/-- The absolute Chebyshev gap at the positive critical cosine is C_d. -/
theorem chebyshev_gap_at_critical_cosine {d : ℕ} (hd : 3 ≤ d) :
    |Real.cos (ContinuousBranch.angle (d : ℝ)) ^ d -
      (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval
        (Real.cos (ContinuousBranch.angle (d : ℝ)))| = sharpScalarConstant d := by
  rw [← scalarAngleValue_eq_chebyshev_gap]
  exact (scalar_half_abs_eq_sharp_iff hd
    (ContinuousBranch.angle_pos (dimension_gt_two hd)).le
    (ContinuousBranch.angle_lt_half_pi (dimension_gt_two hd)).le).mpr rfl

/-- Unique equality point on the nonnegative half of the cosine interval. -/
theorem chebyshev_gap_nonneg_eq_sharp_iff {d : ℕ} (hd : 3 ≤ d) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| = sharpScalarConstant d ↔
      x = Real.cos (ContinuousBranch.angle (d : ℝ)) := by
  constructor
  · intro he
    have hxmin : -1 ≤ x := by linarith
    rw [chebyshev_gap_eq_scalar_arccos d x ⟨hxmin, hx1⟩] at he
    have ha := (scalar_half_abs_eq_sharp_iff hd (Real.arccos_nonneg x)
      (Real.arccos_le_pi_div_two.mpr hx0)).mp he
    have hc := congrArg Real.cos ha
    simpa only [Real.cos_arccos hxmin hx1] using hc
  · rintro rfl
    exact chebyshev_gap_at_critical_cosine hd

/-- Equality in the sharp norm bound on [-1,1] occurs exactly at the two critical cosines. -/
theorem chebyshev_gap_eq_sharp_iff {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : |x| ≤ 1) :
    |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| = sharpScalarConstant d ↔
      x = Real.cos (ContinuousBranch.angle (d : ℝ)) ∨
      x = -Real.cos (ContinuousBranch.angle (d : ℝ)) := by
  constructor
  · intro he
    by_cases hx0 : 0 ≤ x
    · exact Or.inl ((chebyshev_gap_nonneg_eq_sharp_iff hd hx0 (abs_le.mp hx).2).mp he)
    · have hn0 : 0 ≤ -x := by linarith
      have hn1 : -x ≤ 1 := by linarith [(abs_le.mp hx).1]
      have hneg := (chebyshev_gap_abs_neg d x).trans he
      have hc := (chebyshev_gap_nonneg_eq_sharp_iff hd hn0 hn1).mp hneg
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact chebyshev_gap_at_critical_cosine hd
    · rw [chebyshev_gap_abs_neg]
      exact chebyshev_gap_at_critical_cosine hd

/-- The existing full-interval norm bound, identified with C_d. -/
theorem chebyshev_gap_le_sharp {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : |x| ≤ 1) :
    |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| ≤ sharpScalarConstant d := by
  rw [← scalar_at_critical_angle hd]
  apply chebyshev_gap_full_interval_bound (by omega)
    (ContinuousBranch.angle (d : ℝ)) ?_ x hx
  intro t ht
  simpa only [ContinuousBranch.constant, ContinuousBranch.value_natCast] using
    ContinuousBranch.value_le_constant (dimension_gt_two hd) ht

/-- Exact source orientation: |T_d(x)-x^d| = C_d iff x is plus or minus c_d. -/
theorem chebyshev_norm_eq_sharp_iff {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : |x| ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x - x ^ d| = sharpScalarConstant d ↔
      x = Real.cos (ContinuousBranch.angle (d : ℝ)) ∨
      x = -Real.cos (ContinuousBranch.angle (d : ℝ)) := by
  rw [abs_sub_comm]
  exact chebyshev_gap_eq_sharp_iff hd hx

/-- The complete maximizing set, expressed without presupposing the value of the maximum. -/
theorem scalar_maximizers_iff {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∀ y ∈ Icc (-1 : ℝ) 1,
      |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval y - y ^ d| ≤
        |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x - x ^ d|) ↔
      x = Real.cos (ContinuousBranch.angle (d : ℝ)) ∨
      x = -Real.cos (ContinuousBranch.angle (d : ℝ)) := by
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have hcx := critical_cos_mem_Ioo hd
  have hcabs : |Real.cos (ContinuousBranch.angle (d : ℝ))| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hcx.1], hcx.2.le⟩
  constructor
  · intro hmax
    apply (chebyshev_norm_eq_sharp_iff hd hxabs).mp
    apply le_antisymm
    · simpa only [abs_sub_comm] using chebyshev_gap_le_sharp hd hxabs
    · have hc := hmax (Real.cos (ContinuousBranch.angle (d : ℝ))) (abs_le.mp hcabs)
      rw [abs_sub_comm, chebyshev_gap_at_critical_cosine hd] at hc
      exact hc
  · intro he y hy
    rw [(chebyshev_norm_eq_sharp_iff hd hxabs).mpr he]
    simpa only [abs_sub_comm] using chebyshev_gap_le_sharp hd (abs_le.mpr hy)

/-- The geometric and Chebyshev clauses of the source critical-polynomial corollary. -/
theorem source_critical_geometry {d : ℕ} (hd : 3 ≤ d) :
    (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval
        (Real.cos (ContinuousBranch.angle (d : ℝ))) =
      Real.cos (ContinuousBranch.angle (d : ℝ)) ^ (d - 1) ∧
    sharpScalarConstant d =
      (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 2)).eval
        (Real.cos (ContinuousBranch.angle (d : ℝ))) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1,
      (∀ y ∈ Icc (-1 : ℝ) 1,
        |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval y - y ^ d| ≤
          |(Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x - x ^ d|) ↔
        x = Real.cos (ContinuousBranch.angle (d : ℝ)) ∨
        x = -Real.cos (ContinuousBranch.angle (d : ℝ))) := by
  exact ⟨chebyshev_U_stationary hd, sharp_constant_eq_chebyshev_U hd,
    fun _ hx => scalar_maximizers_iff hd hx⟩

end CF.P01.CriticalGeometry

#print axioms CF.P01.CriticalGeometry.chebyshev_U_stationary
#print axioms CF.P01.CriticalGeometry.sharp_constant_eq_chebyshev_U
#print axioms CF.P01.CriticalGeometry.chebyshev_norm_eq_sharp_iff
#print axioms CF.P01.CriticalGeometry.scalar_maximizers_iff
#print axioms CF.P01.CriticalGeometry.source_critical_geometry
