import CF.P01.RealIntervalDefs
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# P01 A16: the uniform one-negative-coordinate extremizer

The source witness is realized on the actual probability space `Fin d`.
Every atom has mass `1/d`; atom `k` has its unique negative coordinate at `k`.
The mean loss is exactly `2/d`, and the joint product is identically `-1`.
All finite probability interfaces retain every positive dimension; the sharp
absolute-defect formula has the source range `d >= 2`.
-/

open MeasureTheory

namespace CF.P01.RealInterval

/-- The uniform probability mass function, with literal real weights `1/d`. -/
noncomputable def uniformPMF (d : ℕ) (hd : 0 < d) : PMF (Fin d) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hRealSum : (∑ _k : Fin d, (1 / (d : ℝ))) = 1 := by
    calc
      (∑ _k : Fin d, (1 / (d : ℝ))) =
          (d : ℝ) * (1 / (d : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_one_div_cancel hd0
  have hSum : (∑ _k : Fin d, ENNReal.ofReal (1 / (d : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    rw [hRealSum]
    norm_num
  exact PMF.ofFintype (fun _ => ENNReal.ofReal (1 / (d : ℝ))) hSum

/-- The probability measure on the location of the unique negative sign. -/
noncomputable def witnessMeasure (d : ℕ) (hd : 0 < d) : Measure (Fin d) :=
  (uniformPMF d hd).toMeasure

theorem witnessMeasure_probability (d : ℕ) (hd : 0 < d) :
    IsProbabilityMeasure (witnessMeasure d hd) := by
  unfold witnessMeasure
  infer_instance

@[simp] theorem uniformPMF_apply (d : ℕ) (hd : 0 < d) (k : Fin d) :
    uniformPMF d hd k = ENNReal.ofReal (1 / (d : ℝ)) := by
  rfl

theorem uniformPMF_toReal (d : ℕ) (hd : 0 < d) (k : Fin d) :
    (uniformPMF d hd k).toReal = 1 / (d : ℝ) := by
  rw [uniformPMF_apply, ENNReal.toReal_ofReal (by positivity)]

theorem witnessMeasure_singleton (d : ℕ) (hd : 0 < d) (k : Fin d) :
    witnessMeasure d hd {k} = ENNReal.ofReal (1 / (d : ℝ)) := by
  unfold witnessMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  exact uniformPMF_apply d hd k

/-- Every real integral is the exact finite uniform average. -/
theorem witness_integral {d : ℕ} (hd : 0 < d) (f : Fin d → ℝ) :
    (∫ k, f k ∂witnessMeasure d hd) = (1 / (d : ℝ)) * ∑ k, f k := by
  change (∫ k, f k ∂(uniformPMF d hd).toMeasure) = _
  rw [PMF.integral_eq_sum]
  simp_rw [uniformPMF_toReal, smul_eq_mul]
  rw [Finset.mul_sum]

/-- The `j`-th coordinate at atom `k`: exactly coordinate `k` is negative. -/
def singleNegative {d : ℕ} (j k : Fin d) : ℝ :=
  if k = j then -1 else 1

theorem singleNegative_measurable {d : ℕ} (j : Fin d) :
    Measurable (singleNegative j) :=
  measurable_of_finite _

@[simp] theorem singleNegative_abs {d : ℕ} (j k : Fin d) :
    |singleNegative j k| = 1 := by
  unfold singleNegative
  split_ifs <;> norm_num

@[simp] theorem singleNegative_eq_neg_one_iff {d : ℕ} (j k : Fin d) :
    singleNegative j k = -1 ↔ k = j := by
  by_cases h : k = j <;> norm_num [singleNegative, h]

theorem singleNegative_negative_coordinates {d : ℕ} (k : Fin d) :
    (Finset.univ.filter (fun j : Fin d => singleNegative j k = -1)) = {k} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    singleNegative_eq_neg_one_iff, Finset.mem_singleton]
  exact eq_comm

theorem singleNegative_product {d : ℕ} (k : Fin d) :
    (∏ j : Fin d, singleNegative j k) = -1 := by
  simp [singleNegative]

/-- The sum over possible locations loses exactly two at one location. -/
theorem singleNegative_sum {d : ℕ} (j : Fin d) :
    (∑ k : Fin d, singleNegative j k) = (d : ℝ) - 2 := by
  calc
    (∑ k : Fin d, singleNegative j k) =
        ∑ k : Fin d, (1 - if k = j then (2 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases h : k = j <;> norm_num [singleNegative, h]
    _ = (d : ℝ) - 2 := by
      rw [Finset.sum_sub_distrib]
      simp

theorem witness_marginal {d : ℕ} (hd : 0 < d) (j : Fin d) :
    (∫ k, singleNegative j k ∂witnessMeasure d hd) = 1 - 2 / (d : ℝ) := by
  rw [witness_integral hd, singleNegative_sum]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  field_simp [hd0]

theorem witness_joint {d : ℕ} (hd : 0 < d) :
    (∫ k, ∏ j : Fin d, singleNegative j k ∂witnessMeasure d hd) = -1 := by
  letI : IsProbabilityMeasure (witnessMeasure d hd) := witnessMeasure_probability d hd
  simp_rw [singleNegative_product]
  simp

/-- The source law attains the sharp constant, including the zero means at `d=2`. -/
theorem witness_defect {d : ℕ} (hd : 2 ≤ d) :
    defect (witnessMeasure d (by omega)) singleNegative = constant d := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hbase : 0 ≤ 1 - 2 / (d : ℝ) := by
    exact sub_nonneg.mpr ((div_le_one hdpos).mpr hdR)
  have hpow : 0 ≤ (1 - 2 / (d : ℝ)) ^ d := pow_nonneg hbase d
  unfold defect signedDefect
  rw [witness_joint]
  simp_rw [witness_marginal]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [abs_of_nonpos (by linarith)]
  unfold constant
  ring

theorem witness_marginal_two (j : Fin 2) :
    (∫ k, singleNegative j k ∂witnessMeasure 2 (by decide)) = 0 := by
  simpa using witness_marginal (d := 2) (by decide) j

end CF.P01.RealInterval

#print axioms CF.P01.RealInterval.witnessMeasure_probability
#print axioms CF.P01.RealInterval.witness_marginal
#print axioms CF.P01.RealInterval.witness_defect
