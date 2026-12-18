import CF.P01.GammaDistanceDefs
import CF.P01.GammaLaplace
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# P01 A15: the actual Gamma measure and its Laplace integral

The density-to-integral bridge is retained for every positive real rate and
every complex-valued integrand. The characteristic function is then reduced
to the same complex Laplace integral used in the source.
-/

open Set MeasureTheory

namespace CF.P01.GammaDistance

theorem integral_gammaMeasure_eq {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (f : ℝ → ℂ) :
    (∫ x, f x ∂ProbabilityTheory.gammaMeasure α r) =
      ∫ x in Ioi 0,
        ((r ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) *
          f x := by
  rw [ProbabilityTheory.gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (by exact (ProbabilityTheory.measurable_gammaPDFReal α r).ennreal_ofReal)
      (by exact ae_of_all _ fun x => ENNReal.ofReal_lt_top) f]
  have hpdf (x : ℝ) : (ProbabilityTheory.gammaPDF α r x).toReal =
      ProbabilityTheory.gammaPDFReal α r x := by
    exact ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg hα hr x)
  simp_rw [hpdf, Complex.real_smul]
  have heq : (fun x : ℝ => (ProbabilityTheory.gammaPDFReal α r x : ℂ) * f x) =
      (Ici (0 : ℝ)).indicator (fun x =>
        ((r ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) *
          f x) := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [ProbabilityTheory.gammaPDFReal, hx]
    · simp [ProbabilityTheory.gammaPDFReal, hx]
  have hi := congrArg (fun g : ℝ → ℂ => ∫ x, g x) heq
  simpa only [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi] using hi

theorem charFun_gammaMeasure_eq_laplace {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (t : ℝ) :
    charFun (ProbabilityTheory.gammaMeasure α r) t =
      ((r ^ α / Real.Gamma α : ℝ) : ℂ) *
        ∫ x : ℝ in Ioi 0, ((x ^ (α - 1) : ℝ) : ℂ) *
          Complex.exp (-(((r : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ))) := by
  rw [charFun_apply_real, integral_gammaMeasure_eq hα hr, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  have he : Complex.exp (↑(-(r * x)) : ℂ) *
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp (-(((r : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = ((r ^ α / Real.Gamma α : ℝ) : ℂ) *
        (((x ^ (α - 1) : ℝ) : ℂ) *
          (Complex.exp (↑(-(r * x)) : ℂ) *
            Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [he]

theorem charFun_gammaMeasure {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (t : ℝ) :
    charFun (ProbabilityTheory.gammaMeasure α r) t =
      ((r ^ α : ℝ) : ℂ) *
        ((r : ℂ) - (t : ℂ) * Complex.I) ^ (-(α : ℂ)) := by
  have hz : 0 < ((r : ℂ) - (t : ℂ) * Complex.I).re := by simpa using hr
  rw [charFun_gammaMeasure_eq_laplace hα hr,
    integral_rpow_mul_exp_neg_mul_complex hα hz]
  have hΓ : (Real.Gamma α : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos hα).ne'
  rw [Complex.ofReal_div]
  field_simp [hΓ]

theorem charFun_gammaMeasure_unit {α : ℝ} (hα : 0 < α) (t : ℝ) :
    charFun (ProbabilityTheory.gammaMeasure α 1) t = kernel α t := by
  simpa [kernel] using charFun_gammaMeasure hα (show (0 : ℝ) < 1 by norm_num) t

theorem charFun_distance_eq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ‖charFun (Measure.dirac (0 : ℝ)) t -
      charFun (ProbabilityTheory.gammaMeasure α 1) t‖ = distance α t := by
  simp [charFun_gammaMeasure_unit hα, distance, charFun_dirac]

end CF.P01.GammaDistance

#print axioms CF.P01.GammaDistance.charFun_gammaMeasure
