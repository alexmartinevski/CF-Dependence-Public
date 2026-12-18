import CF.P01.CosineJensen
import Mathlib.Analysis.MeanInequalities

/-!
# FORM P01 R83 — finite AM-GM and cosine equal-angle majorization

For d>=1 and angles in [0, pi/2], the exact analytic inequality is
  prod cos(theta_i) <= cos((sum theta_i)/d)^d.

The proof is finite AM-GM with weights 1/d, followed by the
kernel-checked Jensen component. It does not assume a finite-support
coupling and does not use a computational optimization certificate.

This is the principal equal-angle reduction candidate for P01 thm:Cd.
-/

namespace CF.P01

/-- Equal-weight AM–GM, on an arbitrary nonnegative finite vector.
    The source dimension is kept explicit in the power. -/
theorem finite_uniform_amgm
    {d : ℕ} (hd : 0 < d)
    (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i : Fin d, z i) ≤
      ((∑ i : Fin d, z i) / (d : ℝ)) ^ d := by
  have hW : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ ((d : ℝ)⁻¹) := by
    intro i hi
    positivity
  have hZ : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ z i := by
    intro i hi
    exact hz i
  have hWeight : (∑ i : Fin d, ((d : ℝ)⁻¹)) = 1 := by
    simpa only [one_div] using uniform_cosine_weights_sum hd
  have hGM := Real.geom_mean_le_arith_mean_weighted
    (Finset.univ : Finset (Fin d))
    (fun _ : Fin d => ((d : ℝ)⁻¹)) z hW hWeight hZ
  have hProdPow :
      (∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹) =
        ∏ i : Fin d, z i ^ ((d : ℝ)⁻¹) := by
    exact (Real.finsetProd_rpow
      (Finset.univ : Finset (Fin d)) z hZ ((d : ℝ)⁻¹)).symm
  have hSum :
      (∑ i : Fin d, ((d : ℝ)⁻¹) * z i) =
        (∑ i : Fin d, z i) / (d : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  have hAM :
      (∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹) ≤
        (∑ i : Fin d, z i) / (d : ℝ) := by
    rw [hProdPow, ← hSum]
    exact hGM
  have hProdNonneg : 0 ≤ ∏ i : Fin d, z i :=
    Finset.prod_nonneg (fun i hi => hz i)
  have hPow :
      ((∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹)) ^ d ≤
        ((∑ i : Fin d, z i) / (d : ℝ)) ^ d :=
    pow_le_pow_left₀ (Real.rpow_nonneg hProdNonneg _) hAM d
  calc
    (∏ i : Fin d, z i) =
        ((∏ i : Fin d, z i) ^ ((d : ℝ)⁻¹)) ^ d :=
      (Real.rpow_inv_natCast_pow hProdNonneg (Nat.ne_of_gt hd)).symm
    _ ≤ _ := hPow

/-- The equal-angle reduction, with precise coefficients 1/d and
    arbitrary nonnegative first-quadrant angles. -/
theorem cosine_equal_angle_majorization
    {d : ℕ} (hd : 0 < d)
    (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∏ i : Fin d, Real.cos (θ i)) ≤
      Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) ^ d := by
  have hCos : ∀ i, 0 ≤ Real.cos (θ i) := by
    intro i
    have hπ : 0 ≤ Real.pi / 2 := by positivity
    exact Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr hπ).trans (hθ i).1, (hθ i).2⟩
  have hGM := finite_uniform_amgm hd
    (fun i => Real.cos (θ i)) hCos
  have hJensen := cosine_uniform_mean_le hd θ hθ
  have hAvgNonneg :
      0 ≤ (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) := by
    exact div_nonneg
      (Finset.sum_nonneg fun i hi => hCos i)
      (Nat.cast_nonneg _)
  exact hGM.trans (pow_le_pow_left₀ hAvgNonneg hJensen d)

end CF.P01

#print axioms CF.P01.finite_uniform_amgm
#print axioms CF.P01.cosine_equal_angle_majorization
