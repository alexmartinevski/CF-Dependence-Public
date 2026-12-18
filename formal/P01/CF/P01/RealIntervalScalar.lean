import CF.P01.RealIntervalCube
import CF.P01.EqualAngleAMGM

/-!
# P01 A16: the exact scalar envelope for real unit intervals

The accepted finite AM-GM theorem reduces normalized means to one scalar.
The envelope has its exact derivative and is antitone on [-1,0], yielding
the natural sharp coefficient 2/d. Zero means and d=2 are retained.
-/

open Set

namespace CF.P01.RealInterval

noncomputable def envelope (d : ℕ) (a : ℝ) : ℝ :=
  (((d : ℝ) - 1 + a) / (d : ℝ)) ^ d - a

theorem constant_base_mem_Icc {d : ℕ} (hd : 2 ≤ d) :
    1 - 2 / (d : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  constructor
  · have hdiv : (2 : ℝ) / d ≤ 1 := (div_le_iff₀ hdpos).mpr (by linarith)
    linarith
  · have hdiv : (0 : ℝ) ≤ 2 / d := by positivity
    linarith

theorem one_le_constant {d : ℕ} (hd : 2 ≤ d) : 1 ≤ constant d := by
  unfold constant
  exact le_add_of_nonneg_right (pow_nonneg (constant_base_mem_Icc hd).1 d)

theorem constant_le_two {d : ℕ} (hd : 2 ≤ d) : constant d ≤ 2 := by
  have h := pow_le_one₀ (n := d)
    (constant_base_mem_Icc hd).1 (constant_base_mem_Icc hd).2
  unfold constant
  linarith

@[simp] theorem constant_two : constant 2 = 1 := by
  norm_num [constant]

theorem continuous_envelope (d : ℕ) : Continuous (envelope d) := by
  unfold envelope
  fun_prop

/-- Exact derivative: the factor d cancels the derivative 1/d of the affine base. -/
theorem hasDerivAt_envelope {d : ℕ} (hd : 0 < d) (a : ℝ) :
    HasDerivAt (envelope d)
      ((((d : ℝ) - 1 + a) / (d : ℝ)) ^ (d - 1) - 1) a := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hlin : HasDerivAt
      (fun x : ℝ => ((d : ℝ) - 1 + x) / (d : ℝ)) (1 / (d : ℝ)) a := by
    simpa using ((hasDerivAt_id a).const_add ((d : ℝ) - 1)).div_const (d : ℝ)
  have h := (hlin.fun_pow d).sub (hasDerivAt_id a)
  have hcoef :
      (d : ℝ) * (((d : ℝ) - 1 + a) / (d : ℝ)) ^ (d - 1) *
          (1 / (d : ℝ)) - 1 =
        (((d : ℝ) - 1 + a) / (d : ℝ)) ^ (d - 1) - 1 := by
    field_simp [hd0] <;> ring
  rw [hcoef] at h
  exact h

theorem envelope_base_mem_Icc {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 0) :
    ((d : ℝ) - 1 + a) / (d : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  constructor
  · apply div_nonneg
    · linarith [ha.1]
    · exact hdpos.le
  · apply (div_le_iff₀ hdpos).mpr
    linarith [ha.2]

theorem deriv_envelope_nonpos {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 0) :
    deriv (envelope d) a ≤ 0 := by
  rw [(hasDerivAt_envelope (by omega : 0 < d) a).deriv]
  exact sub_nonpos.mpr
    (pow_le_one₀ (envelope_base_mem_Icc hd ha).1 (envelope_base_mem_Icc hd ha).2)

theorem antitoneOn_envelope {d : ℕ} (hd : 2 ≤ d) :
    AntitoneOn (envelope d) (Icc (-1 : ℝ) 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) (continuous_envelope d).continuousOn
  · intro a ha
    exact (hasDerivAt_envelope (by omega : 0 < d) a).differentiableAt.differentiableWithinAt
  · intro a ha
    exact deriv_envelope_nonpos hd (interior_subset ha)

theorem envelope_neg_one_eq_constant {d : ℕ} (hd : 0 < d) :
    envelope d (-1) = constant d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hbase : ((d : ℝ) - 1 + (-1)) / (d : ℝ) = 1 - 2 / (d : ℝ) := by
    field_simp [hd0] <;> ring
  unfold envelope constant
  rw [hbase]
  ring

theorem envelope_le_constant {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 0) :
    envelope d a ≤ constant d := by
  have h := antitoneOn_envelope hd (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
    ha ha.1
  rwa [envelope_neg_one_eq_constant (by omega : 0 < d)] at h

/-- The complete normalized scalar estimate. Each mean may be zero.
The signed joint expectation A is arbitrary in [-1,1] subject only to the
integrated cube inequality. -/
theorem normalized_defect_le_constant {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℝ) (A : ℝ)
    (hm : ∀ j, 0 ≤ m j ∧ m j ≤ 1)
    (hA : -1 ≤ A ∧ A ≤ 1)
    (hsum : (∑ j : Fin d, m j) ≤ (d : ℝ) - 1 + A) :
    |A - ∏ j : Fin d, m j| ≤ constant d := by
  have hB0 : 0 ≤ ∏ j : Fin d, m j :=
    Finset.prod_nonneg (fun j _ => (hm j).1)
  have hB1 : (∏ j : Fin d, m j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (hm j).1) (fun j _ => (hm j).2)
  by_cases hAnonneg : 0 ≤ A
  · exact (abs_le.mpr ⟨by linarith, by linarith [hA.2]⟩).trans (one_le_constant hd)
  · have hA0 : A ≤ 0 := (lt_of_not_ge hAnonneg).le
    have hdiff : A - (∏ j : Fin d, m j) ≤ 0 := by linarith
    rw [abs_of_nonpos hdiff]
    have hAM := CF.P01.finite_uniform_amgm (by omega : 0 < d) m (fun j => (hm j).1)
    have havg0 : (0 : ℝ) ≤ (∑ j : Fin d, m j) / (d : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun j _ => (hm j).1)) (Nat.cast_nonneg d)
    have hbase :
        (∑ j : Fin d, m j) / (d : ℝ) ≤ ((d : ℝ) - 1 + A) / (d : ℝ) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg d)
    have hpow := pow_le_pow_left₀ havg0 hbase d
    have henv := envelope_le_constant hd (show A ∈ Icc (-1 : ℝ) 0 from ⟨hA.1, hA0⟩)
    unfold envelope at henv
    linarith

end CF.P01.RealInterval

#print axioms CF.P01.RealInterval.hasDerivAt_envelope
#print axioms CF.P01.RealInterval.normalized_defect_le_constant
