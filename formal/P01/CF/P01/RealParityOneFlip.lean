import CF.P01.RealParityTransport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-!
# P01 A22: constructive one-flip finite witness arithmetic

A sign anchor a=(a_i), a_i=±1, is assigned mass 1-W and its
single-coordinate flips are assigned masses w_i. Whenever
w_i=(1-a_i*m_i)/2≥0 and W=Σ w_i≤1, the resulting weighted
finite construction has the exact prescribed means m_i, with
joint product equal to (∏ a_i)*(1-2W).

This is the algebraic, exact finite-witness precursor to
a PMF/Measure implementation. There is no numerical search.
-/

namespace CF.P01.RealParityOneFlip

/-- The sign configuration after flipping the i-th coordinate. -/
def flip {d : ℕ} (a : Fin d → ℝ) (i j : Fin d) : ℝ :=
  a j * (if i = j then -1 else 1)

/-- A single coordinate flip negates the full sign product. -/
theorem flip_product {d : ℕ} (a : Fin d → ℝ) (i : Fin d) :
    (∏ j : Fin d, flip a i j) = -(∏ j : Fin d, a j) := by
  classical
  have h :
      (∏ j : Fin d, flip a i j) =
        (∏ j : Fin d, a j) *
          (∏ j : Fin d, if i = j then (-1 : ℝ) else 1) := by
    simp only [flip, Finset.prod_mul_distrib]
  rw [h]
  have hs : (∏ j : Fin d, if i = j then (-1 : ℝ) else 1) = -1 := by
    simp
  rw [hs]
  ring

/-- The exact weighted j-th marginal for mass 1-Σ w at the anchor and
mass w_i at its i-th flip. -/
theorem weighted_flip_marginal {d : ℕ}
    (a w : Fin d → ℝ) (j : Fin d) :
    (1 - ∑ i : Fin d, w i) * a j +
      (∑ i : Fin d, w i * flip a i j) =
        a j * (1 - 2 * w j) := by
  classical
  have hs :
      (∑ i : Fin d, w i * flip a i j) =
        (∑ i : Fin d, w i) * a j - 2 * w j * a j := by
    calc
      (∑ i : Fin d, w i * flip a i j) =
        ∑ i : Fin d, (w i * a j - if i = j then 2 * w i * a j else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hij : i = j <;> simp [flip, hij] <;> ring
      _ = (∑ i : Fin d, w i * a j) -
        (∑ i : Fin d, if i = j then 2 * w i * a j else 0) := by
          rw [Finset.sum_sub_distrib]
      _ = _ := by
          rw [← Finset.sum_mul]
          simp
  rw [hs]
  ring

/-- The same finite construction's joint sign-product expectation. -/
theorem weighted_flip_product {d : ℕ} (a w : Fin d → ℝ) :
    (1 - ∑ i : Fin d, w i) * (∏ j : Fin d, a j) +
      (∑ i : Fin d, w i * (∏ j : Fin d, flip a i j)) =
        (∏ j : Fin d, a j) * (1 - 2 * ∑ i : Fin d, w i) := by
  simp_rw [flip_product]
  rw [← Finset.sum_mul]
  ring

/-- The nonnegative cost of moving one fixed sign toward a prescribed
real mean, with |a_i|=1 and |m_i|≤1. -/
noncomputable def flipWeight {d : ℕ} (a m : Fin d → ℝ) (i : Fin d) : ℝ :=
  (1 - a i * m i) / 2

theorem flipWeight_nonneg {d : ℕ} (a m : Fin d → ℝ)
    (ha : ∀ i, |a i| = 1) (hm : ∀ i, |m i| ≤ 1)
    (i : Fin d) : 0 ≤ flipWeight a m i := by
  have h : |a i * m i| ≤ 1 := by
    rw [abs_mul, ha i, one_mul]
    exact hm i
  have hright := (abs_le.mp h).2
  unfold flipWeight
  linarith

/-- The weighted one-flip construction has the prescribed means
literally, provided the anchor is unit-sign-valued. -/
theorem weighted_flip_marginal_eq_mean {d : ℕ}
    (a m : Fin d → ℝ) (ha : ∀ j, a j ^ 2 = 1) (j : Fin d) :
    (1 - ∑ i : Fin d, flipWeight a m i) * a j +
      (∑ i : Fin d, flipWeight a m i * flip a i j) =
        m j := by
  rw [weighted_flip_marginal]
  unfold flipWeight
  calc
    a j * (1 - 2 * ((1 - a j * m j) / 2)) = a j ^ 2 * m j := by ring
    _ = m j := by rw [ha j, one_mul]

end CF.P01.RealParityOneFlip

#print axioms CF.P01.RealParityOneFlip.flip_product
#print axioms CF.P01.RealParityOneFlip.weighted_flip_marginal
#print axioms CF.P01.RealParityOneFlip.weighted_flip_product
#print axioms CF.P01.RealParityOneFlip.weighted_flip_marginal_eq_mean
