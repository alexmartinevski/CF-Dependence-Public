import CF.P01.Factorization

/-!
# P01 R33: explicit unit-phase normalization of complex marginals

P01 thm:profile (lines 110-112). The multiplier |m|/m, with value 1 at
m=0, rotates m to its nonnegative real modulus and has unit norm.
No arbitrary branch of complex argument is needed.
-/

namespace CF.P01

open MeasureTheory

noncomputable def alignPhase (m : ℂ) : ℂ :=
  if m = 0 then 1 else (‖m‖ : ℂ) / m

theorem alignPhase_mul (m : ℂ) :
    alignPhase m * m = (‖m‖ : ℂ) := by
  by_cases hm : m = 0
  · simp [alignPhase, hm]
  · simp only [alignPhase, if_neg hm]
    field_simp [hm] <;> ring

theorem alignPhase_norm (m : ℂ) : ‖alignPhase m‖ = 1 := by
  by_cases hm : m = 0
  · simp [alignPhase, hm]
  · have hnorm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
    calc
      ‖alignPhase m‖ = ‖(‖m‖ : ℂ)‖ / ‖m‖ := by
        simp [alignPhase, hm, norm_div]
      _ = ‖m‖ / ‖m‖ := by simp
      _ = 1 := div_self hnorm

/-- Each marginal can be independently aligned to the positive real axis. -/
theorem alignPhase_integral
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ℂ) :
    (∫ ω, alignPhase (∫ u, Z u ∂μ) * Z ω ∂μ) =
      (‖∫ u, Z u ∂μ‖ : ℂ) := by
  rw [integral_const_mul]
  exact alignPhase_mul _

/-- All mean phases can be normalized without altering the modulus
    of the complex factorization defect. -/
theorem alignPhase_defect_norm
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Z : Fin d → Ω → ℂ) :
    ‖factorizationDefect μ
      (fun j ω => alignPhase (∫ u, Z j u ∂μ) * Z j ω)‖ =
      ‖factorizationDefect μ Z‖ := by
  exact factorizationDefect_rotate_norm μ
    (fun j => alignPhase (∫ u, Z j u ∂μ)) Z
    (fun j => alignPhase_norm _)

end CF.P01

#print axioms CF.P01.alignPhase_mul
#print axioms CF.P01.alignPhase_norm
#print axioms CF.P01.alignPhase_integral
#print axioms CF.P01.alignPhase_defect_norm
