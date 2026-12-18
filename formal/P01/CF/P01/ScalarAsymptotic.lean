import CF.P01.ScalarBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Ring.Pow

/-!
# FORM P01 R95 — exact natural-coefficient approach to two

This obtains the quantitative universal rate from the already kernel-verified
scalar extremum. Only the cosine quadratic lower bound and Bernoulli's
inequality are used. The estimate is a strictly stronger assertion than
convergence of the finite-dimensional sharp constants.
-/

namespace CF.P01

/-- An exact sharp maximizer has nonnegative gap from two, at most π²/(2d).
    No numerical approximation or case enumeration occurs in this proof. -/
theorem scalar_max_quantitative_rate
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
        scalarAngleValue d β ≤ scalarAngleValue d α) ∧
      0 ≤ 2 - scalarAngleValue d α ∧
      2 - scalarAngleValue d α ≤ Real.pi ^ 2 / (2 * (d : ℝ)) := by
  obtain ⟨α, hα0, hαπ, hMax, hEndpoint, hUpper⟩ :=
    scalarAngleValue_universal_bounds hd
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  let x : ℝ := Real.pi / (d : ℝ)
  have hcosLower : 1 - x ^ 2 / 2 ≤ Real.cos x :=
    Real.one_sub_sq_div_two_le_cos
  have hscale :
      (d : ℝ) * (1 - x ^ 2 / 2) ≤ (d : ℝ) * Real.cos x :=
    mul_le_mul_of_nonneg_left hcosLower hdpos.le
  have hBernoulli :
      1 + (d : ℝ) * (Real.cos x - 1) ≤ Real.cos x ^ d := by
    exact one_add_mul_sub_le_pow (a := Real.cos x)
      (Real.neg_one_le_cos x) d
  have hPowerLower :
      1 - (d : ℝ) * x ^ 2 / 2 ≤ Real.cos x ^ d := by
    nlinarith [hscale, hBernoulli]
  have hFraction :
      (d : ℝ) * x ^ 2 / 2 = Real.pi ^ 2 / (2 * (d : ℝ)) := by
    dsimp [x]
    field_simp [ne_of_gt hdpos]
    <;> ring
  have hRateEndpoint :
      1 - Real.pi ^ 2 / (2 * (d : ℝ)) ≤ Real.cos x ^ d := by
    rw [← hFraction]
    exact hPowerLower
  have hEndpoint' : 1 + Real.cos x ^ d ≤ scalarAngleValue d α := by
    simpa only [x] using hEndpoint
  refine ⟨α, hα0, hαπ, hMax, by linarith, ?_⟩
  linarith [hRateEndpoint, hEndpoint']

/-- Explicit epsilon consequence of the source constant estimate. -/
theorem scalar_max_epsilon_rate
    {d : ℕ} (hd : 2 ≤ d) (ε : ℝ)
    (hε : 0 < ε) (hdlarge : Real.pi ^ 2 < 2 * (d : ℝ) * ε) :
    ∃ α : ℝ,
      0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
        scalarAngleValue d β ≤ scalarAngleValue d α) ∧
      0 ≤ 2 - scalarAngleValue d α ∧
      2 - scalarAngleValue d α < ε := by
  obtain ⟨α, hα0, hαπ, hMax, hNonneg, hRate⟩ :=
    scalar_max_quantitative_rate hd
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hdenom : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hright : Real.pi ^ 2 < ε * (2 * (d : ℝ)) := by
    nlinarith [hdlarge]
  have hsmall : Real.pi ^ 2 / (2 * (d : ℝ)) < ε :=
    (div_lt_iff₀ hdenom).2 hright
  exact ⟨α, hα0, hαπ, hMax, hNonneg, hRate.trans_lt hsmall⟩

end CF.P01

#print axioms CF.P01.scalar_max_quantitative_rate
#print axioms CF.P01.scalar_max_epsilon_rate
