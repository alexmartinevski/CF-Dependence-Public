import CF.P01.StrictMidpointGain
import CF.P01.ScalarLimit

/-!
# FORM P01 R98 — exact finite-index angle lift for strict dimensional growth

An (n+3)-angle equal configuration is lifted to n+4 angles by replacing
one angle alpha with two angles alpha/2. Every identity is symbolic:
no sampled angles, interval certificates, or search over cases.
-/

namespace CF.P01

/-- Two half-angles and n+2 untouched copies of alpha. -/
noncomputable def splitAngleArray (n : ℕ) (α : ℝ) : Fin (n + 4) → ℝ :=
  Fin.cons (α / 2) (Fin.cons (α / 2) (fun _ : Fin (n + 2) => α))

/-- The lifted angle sum is exactly the original (n+3)-angle sum. -/
theorem splitAngleArray_sum (n : ℕ) (α : ℝ) :
    (∑ i : Fin (n + 4), splitAngleArray n α i) =
      (n + 3 : ℝ) * α := by
  unfold splitAngleArray
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_const]
  simp only [Finset.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The product replaces one factor cos(alpha) by cos(alpha/2)^2. -/
theorem splitAngleArray_cos_product (n : ℕ) (α : ℝ) :
    (∏ i : Fin (n + 4), Real.cos (splitAngleArray n α i)) =
      Real.cos α ^ (n + 2) * Real.cos (α / 2) ^ 2 := by
  unfold splitAngleArray
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Finset.prod_const]
  simp only [Finset.card_fin]
  ring

/-- The two-half-angle construction preserves the first quadrant. -/
theorem splitAngleArray_first_quadrant (n : ℕ) (α : ℝ)
    (hα0 : 0 ≤ α) (hαhalf : α ≤ Real.pi / 2) :
    ∀ i : Fin (n + 4),
      0 ≤ splitAngleArray n α i ∧
        splitAngleArray n α i ≤ Real.pi / 2 := by
  have hh0 : 0 ≤ α / 2 := by positivity
  have hh2 : α / 2 ≤ Real.pi / 2 := by linarith
  intro i
  induction i using Fin.cases with
  | zero =>
      simpa [splitAngleArray] using
        (show 0 ≤ α / 2 ∧ α / 2 ≤ Real.pi / 2 from ⟨hh0, hh2⟩)
  | succ j =>
      induction j using Fin.cases with
      | zero =>
          simpa [splitAngleArray] using
            (show 0 ≤ α / 2 ∧ α / 2 ≤ Real.pi / 2 from ⟨hh0, hh2⟩)
      | succ k =>
          simpa [splitAngleArray] using
            (show 0 ≤ α ∧ α ≤ Real.pi / 2 from ⟨hα0, hαhalf⟩)

end CF.P01

#print axioms CF.P01.splitAngleArray_sum
#print axioms CF.P01.splitAngleArray_cos_product
#print axioms CF.P01.splitAngleArray_first_quadrant
