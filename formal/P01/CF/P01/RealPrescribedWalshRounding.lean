import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P01 A23-W: finite Walsh rounding of a real cube point

The binary kernel is a probability mass distribution for every point of
the real unit cube. All squarefree subset moments are preserved exactly.
There is no conditional probability, no division by parity-class mass,
and no appeal to the parity-polytope vertex theorem.

This is a candidate until the exact-source Lean CI has passed.
-/

namespace CF.P01.RealPrescribedWalshRounding

/-- The probability of a negative sign at mean x is (1-x)/2. -/
noncomputable def bitWeight (x : ℝ) (b : Bool) : ℝ :=
  if b then (1 - x) / 2 else (1 + x) / 2

/-- True denotes -1, and false denotes +1. -/
noncomputable def bitSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem bitWeight_nonneg (x : ℝ) (hx : |x| ≤ 1) (b : Bool) :
    0 ≤ bitWeight x b := by
  rcases abs_le.mp hx with ⟨hl, hr⟩
  cases b <;> simp [bitWeight] <;> linarith

theorem bitWeight_sum (x : ℝ) :
    (∑ b : Bool, bitWeight x b) = 1 := by
  simp [bitWeight]
  ring

theorem bitWeight_sign_sum (x : ℝ) :
    (∑ b : Bool, bitWeight x b * bitSign b) = x := by
  simp [bitWeight, bitSign]
  ring

/-- Exact tensor-product / finite-sum interchange for binary coordinates. -/
theorem boolean_product_sum {d : ℕ} (f : Fin d → Bool → ℝ) :
    (∑ s : Fin d → Bool, ∏ i : Fin d, f i (s i)) =
      ∏ i : Fin d, ∑ b : Bool, f i b := by
  classical
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset
      (ι := Fin d) (s := (Finset.univ : Finset Bool)) (g := f))

/-- The full binary sign weight at a real vector x. -/
noncomputable def signWeight {d : ℕ}
    (x : Fin d → ℝ) (s : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, bitWeight (x i) (s i)

theorem signWeight_nonneg {d : ℕ} (x : Fin d → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (s : Fin d → Bool) :
    0 ≤ signWeight x s := by
  classical
  unfold signWeight
  apply Finset.prod_nonneg
  intro i _
  exact bitWeight_nonneg (x i) (hx i) (s i)

/-- Normalization works, without a dimension restriction, including d = 0. -/
theorem signWeight_sum {d : ℕ} (x : Fin d → ℝ) :
    (∑ s : Fin d → Bool, signWeight x s) = 1 := by
  classical
  calc
    (∑ s : Fin d → Bool, signWeight x s) =
        ∏ i : Fin d, ∑ b : Bool, bitWeight (x i) b := by
          simpa only [signWeight] using
            (boolean_product_sum (f := fun i b => bitWeight (x i) b))
    _ = 1 := by simp only [bitWeight_sum, Finset.prod_const_one]

/-- The complete squarefree Walsh-moment identity, for every index subset. -/
theorem signWeight_subset_moment {d : ℕ} (x : Fin d → ℝ)
    (A : Finset (Fin d)) :
    (∑ s : Fin d → Bool,
      signWeight x s * (∏ i ∈ A, bitSign (s i))) =
      ∏ i ∈ A, x i := by
  classical
  have hpoint (s : Fin d → Bool) :
      signWeight x s * (∏ i ∈ A, bitSign (s i)) =
        ∏ i : Fin d,
          bitWeight (x i) (s i) *
            (if i ∈ A then bitSign (s i) else 1) := by
    unfold signWeight
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
  calc
    (∑ s : Fin d → Bool,
      signWeight x s * (∏ i ∈ A, bitSign (s i))) =
        ∑ s : Fin d → Bool,
          ∏ i : Fin d,
            bitWeight (x i) (s i) *
              (if i ∈ A then bitSign (s i) else 1) := by
          apply Finset.sum_congr rfl
          intro s _
          exact hpoint s
    _ = ∏ i : Fin d,
          ∑ b : Bool, bitWeight (x i) b *
            (if i ∈ A then bitSign b else 1) := by
          exact boolean_product_sum
            (f := fun i b =>
              bitWeight (x i) b *
                (if i ∈ A then bitSign b else 1))
    _ = ∏ i : Fin d, (if i ∈ A then x i else 1) := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ A
          · simpa only [if_pos hi] using bitWeight_sign_sum (x i)
          · simpa only [if_neg hi, mul_one] using bitWeight_sum (x i)
    _ = ∏ i ∈ A, x i := by
          simp only [Finset.prod_ite_mem, Finset.univ_inter]

end CF.P01.RealPrescribedWalshRounding

#print axioms CF.P01.RealPrescribedWalshRounding.signWeight_sum
#print axioms CF.P01.RealPrescribedWalshRounding.signWeight_subset_moment
