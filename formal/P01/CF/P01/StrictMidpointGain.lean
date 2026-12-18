import CF.P01.UniversalComplexEnvelope

/-!
# FORM P01 R97 candidate — strict two-coordinate angular smoothing

Replacing the pair (alpha, zero) by (alpha/2, alpha/2) preserves
the total angle but strictly increases its cosine product for every
positive alpha with positive cosine. No optimizer derivative is used.
The dimension-changing finite-family bridge is a separate gate.
-/

namespace CF.P01

/-- Exact trigonometric gain of replacing (alpha,0) by its midpoint pair. -/
theorem cosine_pair_midpoint_identity (α : ℝ) :
    Real.cos (α / 2) ^ 2 - Real.cos α =
      Real.sin (α / 2) ^ 2 := by
  have ht := Real.cos_two_mul' (α / 2)
  have h2 : (2 : ℝ) * (α / 2) = α := by ring
  rw [h2] at ht
  linarith

theorem cosine_pair_midpoint_strict (α : ℝ)
    (hα0 : 0 < α) (hαπ : α < Real.pi) :
    Real.cos α < Real.cos (α / 2) ^ 2 := by
  have hs : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsq : 0 < Real.sin (α / 2) ^ 2 := pow_pos hs _
  have hid := cosine_pair_midpoint_identity α
  linarith

/-- Positive common factors preserve the strict midpoint improvement. -/
theorem cosine_pair_product_strict
    {d : ℕ} (hd : 1 ≤ d) (α : ℝ)
    (hcos : 0 < Real.cos α)
    (hα0 : 0 < α) (hαπ : α < Real.pi) :
    Real.cos α ^ d <
      Real.cos α ^ (d - 1) * Real.cos (α / 2) ^ 2 := by
  have heq : d - 1 + 1 = d := by omega
  have hfac : 0 < Real.cos α ^ (d - 1) := pow_pos hcos _
  have hgain := cosine_pair_midpoint_strict α hα0 hαπ
  calc
    Real.cos α ^ d = Real.cos α ^ (d - 1 + 1) := by rw [heq]
    _ = Real.cos α ^ (d - 1) * Real.cos α := pow_succ _ _
    _ < Real.cos α ^ (d - 1) * Real.cos (α / 2) ^ 2 :=
      mul_lt_mul_of_pos_left hgain hfac

end CF.P01

#print axioms CF.P01.cosine_pair_midpoint_identity
#print axioms CF.P01.cosine_pair_midpoint_strict
#print axioms CF.P01.cosine_pair_product_strict
