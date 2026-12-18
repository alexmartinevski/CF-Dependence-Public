import CF.P01.L2Entry
import Mathlib.MeasureTheory.Function.L2Space

/-!
# P01 R41: complex L² integral Cauchy–Schwarz

This is the infinite-probability-space analytic ingredient for P01:
the norm squared of an L² function is its squared-norm integral, and
the integral of g times the conjugate of f is controlled by the
product of these integrals.

The proof uses the genuine complex L² inner product and no
finite-state approximation or computational search.
-/

namespace CF.P01

open MeasureTheory

/-- The squared norm of the L² class of a square-integrable complex
    function is the Bochner integral of its pointwise norm square. -/
theorem complex_l2_norm_sq_as_integral
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  have hCoe : (hf.toLp f : Ω → ℂ) =ᵐ[μ] f :=
    hf.coeFn_toLp
  have hInner : inner ℂ (hf.toLp f) (hf.toLp f) =
      (∫ ω, ((‖f ω‖ ^ 2 : ℝ) : ℂ) ∂μ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hCoe] with ω hw
    rw [hw, RCLike.inner_apply, Complex.mul_conj']
    norm_cast
  have hEq : ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) =
      ((∫ ω, ‖f ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    calc
      ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (hf.toLp f) (hf.toLp f) := by
            calc
              ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) =
                  (‖hf.toLp f‖ : ℂ) ^ 2 := by norm_cast
              _ = inner ℂ (hf.toLp f) (hf.toLp f) :=
                (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)).symm
      _ = (∫ ω, ((‖f ω‖ ^ 2 : ℝ) : ℂ) ∂μ) := hInner
      _ = ((∫ ω, ‖f ω‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_complex_ofReal
  exact Complex.ofReal_injective hEq

/-- Complex integral Cauchy–Schwarz, in its precise Bochner-integral
    form. Both functions may be arbitrarily dependent on the same
    underlying probability space (or more generally any measure space). -/
theorem complex_integral_cs_sq
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℂ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ ω, g ω * star (f ω) ∂μ‖ ^ 2 ≤
      (∫ ω, ‖f ω‖ ^ 2 ∂μ) *
      (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  let F : Ω →₂[μ] ℂ := hf.toLp f
  let G : Ω →₂[μ] ℂ := hg.toLp g
  have hF : (F : Ω → ℂ) =ᵐ[μ] f := hf.coeFn_toLp
  have hG : (G : Ω → ℂ) =ᵐ[μ] g := hg.coeFn_toLp
  have hInner : inner ℂ F G =
      (∫ ω, g ω * star (f ω) ∂μ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF, hG] with ω hfw hgw
    simp only [hfw, hgw, RCLike.inner_apply]
    rfl
  have hCS : ‖inner ℂ F G‖ ≤ ‖F‖ * ‖G‖ :=
    norm_inner_le_norm F G
  have hSq : ‖inner ℂ F G‖ ^ 2 ≤
      ‖F‖ ^ 2 * ‖G‖ ^ 2 := by
    have hh : 0 ≤ ‖inner ℂ F G‖ := norm_nonneg _
    have hprod : 0 ≤ ‖F‖ * ‖G‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖F‖ - ‖G‖)]
  have hFN : ‖F‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
    complex_l2_norm_sq_as_integral μ f hf
  have hGN : ‖G‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ :=
    complex_l2_norm_sq_as_integral μ g hg
  rw [← hInner, ← hFN, ← hGN]
  exact hSq

end CF.P01

#print axioms CF.P01.complex_l2_norm_sq_as_integral
#print axioms CF.P01.complex_integral_cs_sq
