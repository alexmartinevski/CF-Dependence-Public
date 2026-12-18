import CF.P01.ScalarBounds

/-!
# FORM P01 R92: exact saturation-completion gain

A short analytical route to strict increase of integer universal
constants. This supplies the exact trigonometric gain identity and
its positivity on the open unsaturated angle interval.
-/

namespace CF.P01

theorem saturation_complement_gain_identity (R S : ℝ) :
    R * Real.cos (Real.pi - S) + 1 - (R - Real.cos S) =
      (1 - R) * (1 + Real.cos S) := by
  rw [Real.cos_pi_sub]
  ring

theorem saturation_complement_strict_gain (R S : ℝ)
    (hR : R < 1) (hS0 : 0 ≤ S) (hSπ : S < Real.pi) :
    R - Real.cos S < R * Real.cos (Real.pi - S) + 1 := by
  have hcos : -1 < Real.cos S := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hS0 (le_refl Real.pi) hSπ
    simpa only [Real.cos_pi] using h
  have hprod : 0 < (1 - R) * (1 + Real.cos S) := by
    apply mul_pos <;> linarith
  have hid := saturation_complement_gain_identity R S
  nlinarith [hprod]

end CF.P01

#print axioms CF.P01.saturation_complement_gain_identity
#print axioms CF.P01.saturation_complement_strict_gain
