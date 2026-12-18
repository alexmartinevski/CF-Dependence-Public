import CF.P01.DimensionAngleLift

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

#print axioms CF.P01.prescribed_profile_le_sharpScalarConstant
#print axioms CF.P01.sharpScalarConstant_strict_succ_three
#print axioms CF.P01.sharpScalarConstant_strict_succ_of_three
#print axioms CF.P01.scalarAngleValue_two_le_one
#print axioms CF.P01.sharpScalarConstant_two_le_one
#print axioms CF.P01.sharpScalarConstant_three_gt_one
#print axioms CF.P01.sharpScalarConstant_strict_succ
