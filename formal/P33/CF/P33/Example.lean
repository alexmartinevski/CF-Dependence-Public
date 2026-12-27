import CF.P33.Response

/-! # P33 · Example 5.3: the quintic family -/

namespace CF.P33

open Finset Polynomial IntermediateField

theorem T_three : T 3 = 4 := by
  obtain ⟨c, hc, hc'⟩ := T_odd (M := 3) (by decide)
  have h5 : c ∣ 4 := ⟨T 3, by rw [mul_comm]; exact hc⟩
  have h6 := Nat.le_of_dvd (by norm_num) h5
  interval_cases c <;> omega

/-- The base weights `(4, 5, 10, 4)`, their sum `23` and the step `72`. -/
theorem base_three : b 3 0 = 4 ∧ b 3 1 = 5 ∧ b 3 2 = 10 ∧ b 3 3 = 4 ∧ Sb 3 = 23 ∧ Lstep 3 = 72 := by
  have hr : r 3 = 1 := by decide
  have ha : a 3 = 0 := by decide
  obtain ⟨-, -, l3, -, l5, -, -, -, -, -, -, -⟩ := least_values
  have h0 : b 3 0 = 4 := by rw [b_zero, if_pos rfl]
  have h1 : b 3 1 = 5 := by
    rw [b_interior (by norm_num) (by norm_num), res2, if_pos hr.symm, res3, if_neg (by omega),
      ha, T_three, show row 3 (1 - 0) = 2 by decide]; exact l3
  have h2 : b 3 2 = 10 := by
    rw [b_interior (by norm_num) (by norm_num), res2, if_neg (by omega), if_pos (by omega), res3,
      if_neg (by omega), ha, T_three, show row 3 (2 - 0) = 1 by decide]; exact l5
  have h3 : b 3 3 = 4 := by rw [b_last (by norm_num), T_three]
  refine ⟨h0, h1, h2, h3, ?_, ?_⟩
  · simp [Sb, sum_range_succ, h0, h1, h2, h3]
  · rw [Lstep, T_three]; decide

/-- The critical factor `g` of the base law. -/
theorem g_three : gN (b 3) 3 =
    152 * X ^ 5 + 12 * X ^ 4 + 147 * X ^ 3 - 18 * X ^ 2 - 8 * X - 38 := by
  obtain ⟨h0, h1, h2, h3, -, -⟩ := base_three
  have hc : ∀ n : ℤ, (C n : ℤ[X]) = (n : ℤ[X]) := fun n => by simp
  simp only [gN, g, P, sum_range_succ, sum_range_zero, h0, h1, h2, h3, hc]
  norm_num [sum_range_succ]
  ring

/-- **Example 5.3.** For the weights `(4, 5, 10, 4)` increased by any multiples of `72` the value
has degree five, and `1`, the value and the three derivatives form a basis of its field. -/
theorem five (z : ℕ → ℕ) (p : ℕ → ℝ) (hp : p = pw (fun j => b 3 j + 72 * z j) 3) :
    Module.finrank ℚ ℚ⟮D 3 p⟯ = 5 ∧ LinearIndependent ℚ (numbers 3 p) ∧
      Submodule.span ℚ (Set.range (numbers 3 p)) = Subalgebra.toSubmodule ℚ⟮D 3 p⟯.toSubalgebra := by
  have hin : InClass 3 p := ⟨z, by rw [hp, base_three.2.2.2.2.2]⟩
  exact ⟨(hin.good le_rfl).degree, hin.linearIndependent le_rfl, hin.basis_three⟩

end CF.P33
