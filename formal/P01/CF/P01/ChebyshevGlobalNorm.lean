import CF.P01.ChebyshevParity
import CF.P01.SaturationGain

/-!
# FORM P01 R94 — full Chebyshev norm via scalar maximum

The exact full-interval envelope needs no enumeration of critical points.
For angles beyond the first π/d interval, a cosine bound dominates later
oscillations; reflection handles negative x.
-/

namespace CF.P01

open MeasureTheory

theorem scalarAngleValue_half_abs_le_max {d : ℕ} (hd : 2 ≤ d)
    (αmax : ℝ)
    (hmax : ∀ β : ℝ,
      (0 ≤ β ∧ β ≤ Real.pi / (d : ℝ)) →
        scalarAngleValue d β ≤ scalarAngleValue d αmax)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβhalf : β ≤ Real.pi / 2) :
    |scalarAngleValue d β| ≤ scalarAngleValue d αmax := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hπ0 : 0 ≤ Real.pi / (d : ℝ) :=
    div_nonneg Real.pi_pos.le hdpos.le
  have hπhalf : Real.pi / (d : ℝ) ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hdpos).2
    calc
      Real.pi = (Real.pi / 2) * 2 := by ring
      _ ≤ (Real.pi / 2) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
  by_cases hβfirst : β ≤ Real.pi / (d : ℝ)
  · have hFnonneg := scalarAngleValue_nonneg hd β hβ0 hβfirst
    rw [abs_of_nonneg hFnonneg]
    exact hmax β ⟨hβ0, hβfirst⟩
  · have hβlater : Real.pi / (d : ℝ) ≤ β := le_of_not_ge hβfirst
    have hβπ : β ≤ Real.pi := by linarith [Real.pi_pos]
    have hCosOrder : Real.cos β ≤ Real.cos (Real.pi / (d : ℝ)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hπ0 hβπ hβlater
    have hCosβ0 : 0 ≤ Real.cos β :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hβ0], hβhalf⟩
    have hCosP0 : 0 ≤ Real.cos (Real.pi / (d : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hπ0], hπhalf⟩
    have hPow : Real.cos β ^ d ≤ Real.cos (Real.pi / (d : ℝ)) ^ d :=
      pow_le_pow_left₀ hCosβ0 hCosOrder d
    have hEndpoint : 1 + Real.cos (Real.pi / (d : ℝ)) ^ d ≤
        scalarAngleValue d αmax := by
      have hb := hmax (Real.pi / (d : ℝ)) ⟨hπ0, le_rfl⟩
      rw [scalarAngleValue_endpoint hd] at hb
      exact hb
    have hMaxOne : 1 ≤ scalarAngleValue d αmax := by
      nlinarith [pow_nonneg hCosP0 d]
    have hCosDUp : Real.cos ((d : ℝ) * β) ≤ 1 := Real.cos_le_one _
    have hCosDLo : -1 ≤ Real.cos ((d : ℝ) * β) := Real.neg_one_le_cos _
    have hLower : -1 ≤ scalarAngleValue d β := by
      dsimp [scalarAngleValue]
      nlinarith [pow_nonneg hCosβ0 d]
    have hUpper : scalarAngleValue d β ≤ scalarAngleValue d αmax := by
      calc
        scalarAngleValue d β ≤ Real.cos β ^ d + 1 := by
          dsimp [scalarAngleValue]
          linarith [hCosDLo]
        _ ≤ Real.cos (Real.pi / (d : ℝ)) ^ d + 1 := by
          linarith [hPow]
        _ ≤ scalarAngleValue d αmax := by linarith [hEndpoint]
    exact abs_le.mpr ⟨by linarith, hUpper⟩

theorem chebyshev_gap_full_interval_bound
    {d : ℕ} (hd : 2 ≤ d)
    (αmax : ℝ)
    (hmax : ∀ β : ℝ,
      (0 ≤ β ∧ β ≤ Real.pi / (d : ℝ)) →
        scalarAngleValue d β ≤ scalarAngleValue d αmax)
    (x : ℝ) (hx : |x| ≤ 1) :
    |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| ≤
      scalarAngleValue d αmax := by
  have hxinterval := (abs_le.mp hx)
  by_cases hx0 : 0 ≤ x
  · rw [chebyshev_gap_eq_scalar_arccos d x hxinterval]
    exact scalarAngleValue_half_abs_le_max hd αmax hmax
      (Real.arccos x) (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr hx0)
  · let y : ℝ := -x
    have hy0 : 0 ≤ y := by dsimp [y]; linarith
    have hy1 : y ≤ 1 := by dsimp [y]; linarith [hxinterval.1]
    have hparity :
        |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| =
          |y ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval y| := by
      simpa [y] using (chebyshev_gap_abs_neg d y)
    rw [hparity, chebyshev_gap_eq_scalar_arccos d y ⟨by linarith, hy1⟩]
    exact scalarAngleValue_half_abs_le_max hd αmax hmax
      (Real.arccos y) (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr hy0)

theorem chebyshev_gap_full_interval_sharp {d : ℕ} (hd : 2 ≤ d) :
    ∃ x : ℝ,
      |x| ≤ 1 ∧
      (∀ y : ℝ, |y| ≤ 1 →
        |y ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval y| ≤
          |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x|) ∧
      (∃ W : Fin d → Bool → ℂ,
        (∀ i b, ‖W i b‖ = 1) ∧
        (∀ i, (∫ b, W i b ∂fairCoin) = (x : ℂ)) ∧
        ‖factorizationDefect fairCoin W‖ =
          |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x|) := by
  obtain ⟨α, hα, hmax⟩ := scalarAngleValue_max_exists hd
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
    exact hα.2.trans hπdiv
  have hcos0 : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], hαhalf⟩
  have hcos1 : Real.cos α ≤ 1 := Real.cos_le_one _
  have hScalarNonneg := scalarAngleValue_nonneg hd α hα.1 hα.2
  let x : ℝ := Real.cos α
  have hxabs : |x| ≤ 1 := by simp [x, abs_of_nonneg hcos0, hcos1]
  have hgap : x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x =
      scalarAngleValue d α := by
    exact (scalarAngleValue_eq_chebyshev_gap d α).symm
  have hgapAbs : |x ^ d - (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval x| =
      scalarAngleValue d α := by
    rw [hgap, abs_of_nonneg hScalarNonneg]
  refine ⟨x, hxabs, ?_, ?_⟩
  · intro y hy
    rw [hgapAbs]
    exact chebyshev_gap_full_interval_bound hd α hmax y hy
  · obtain ⟨W, hunit, hmean, hdef⟩ :=
      scalar_equal_angle_attained hd α hα.1 hα.2
    refine ⟨W, hunit, ?_, ?_⟩
    · intro i
      simpa [x] using hmean i
    · rw [hgapAbs]
      exact hdef

end CF.P01

#print axioms CF.P01.scalarAngleValue_half_abs_le_max
#print axioms CF.P01.chebyshev_gap_full_interval_bound
#print axioms CF.P01.chebyshev_gap_full_interval_sharp
