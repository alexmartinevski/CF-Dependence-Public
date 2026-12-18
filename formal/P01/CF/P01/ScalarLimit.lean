import CF.P01.ScalarAsymptotic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# FORM P01 R97 candidate — integer sharp constants converge to two

Select a genuine scalar maximizer in each dimension, prove the
value is independent of the selection, and deduce Filter.Tendsto
directly from the natural quantitative error bound in R95.
-/

namespace CF.P01

noncomputable def sharpScalarConstant (d : ℕ) : ℝ :=
  if hd : 2 ≤ d then
    scalarAngleValue d (Classical.choose (scalar_max_quantitative_rate hd))
  else 0

theorem sharpScalarConstant_eq_of_maximizer
    {d : ℕ} (hd : 2 ≤ d) (α : ℝ)
    (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ))
    (hmax : ∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
      scalarAngleValue d β ≤ scalarAngleValue d α) :
    sharpScalarConstant d = scalarAngleValue d α := by
  have hspec := Classical.choose_spec (scalar_max_quantitative_rate hd)
  obtain ⟨hchosen0, hchosenπ, hchosenMax, _, _⟩ := hspec
  have heq :
      scalarAngleValue d (Classical.choose (scalar_max_quantitative_rate hd)) =
        scalarAngleValue d α := by
    apply le_antisymm
    · exact hmax _ hchosen0 hchosenπ
    · exact hchosenMax α hα0 hαπ
  simpa [sharpScalarConstant, hd] using heq

theorem sharpScalarConstant_rate {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ 2 - sharpScalarConstant d ∧
    2 - sharpScalarConstant d ≤ Real.pi ^ 2 / (2 * (d : ℝ)) := by
  have hspec := Classical.choose_spec (scalar_max_quantitative_rate hd)
  obtain ⟨_, _, _, hgap0, hgapRate⟩ := hspec
  simpa [sharpScalarConstant, hd] using
    (show 0 ≤ 2 - scalarAngleValue d (Classical.choose
        (scalar_max_quantitative_rate hd)) ∧
      2 - scalarAngleValue d (Classical.choose
        (scalar_max_quantitative_rate hd)) ≤
          Real.pi ^ 2 / (2 * (d : ℝ)) from ⟨hgap0, hgapRate⟩)

/-- Exact filter convergence of the universal P01 integer constants to 2. -/
theorem sharpScalarConstant_tendsto_two :
    Filter.Tendsto (fun d : ℕ => sharpScalarConstant d) Filter.atTop
      (nhds (2 : ℝ)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi ^ 2 / (2 * ε))
  refine ⟨max 2 N, ?_⟩
  intro d hd
  have hd2 : 2 ≤ d := by omega
  have hNle : N ≤ d := by omega
  have hNreal : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hNle
  have hbig : Real.pi ^ 2 / (2 * ε) < (d : ℝ) :=
    lt_of_lt_of_le hN hNreal
  have hεden : (0 : ℝ) < 2 * ε := by positivity
  have hquad : Real.pi ^ 2 < (d : ℝ) * (2 * ε) :=
    (div_lt_iff₀ hεden).mp hbig
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hden : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hratelt : Real.pi ^ 2 / (2 * (d : ℝ)) < ε := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [hquad]
  obtain ⟨hgap0, hgapLe⟩ := sharpScalarConstant_rate hd2
  have hdist : dist (sharpScalarConstant d) 2 =
      2 - sharpScalarConstant d := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hgap0]
  rw [hdist]
  exact hgapLe.trans_lt hratelt

end CF.P01

#print axioms CF.P01.sharpScalarConstant_eq_of_maximizer
#print axioms CF.P01.sharpScalarConstant_rate
#print axioms CF.P01.sharpScalarConstant_tendsto_two
