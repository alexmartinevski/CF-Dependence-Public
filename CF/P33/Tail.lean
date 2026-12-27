module

public import CF.P33.PairPoly
public import CF.P33.Weights
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.LinearCombination


@[expose] public section

/-! # P33 · The tail at three

Modulo three only the last weights of the class survive, and the integral half of `G` becomes
`X ^ (2a)` times one of four fixed polynomials. -/

namespace CF.P33

open Finset Polynomial

section Quintic

variable {R : (ZMod 3)[X]}

/-- A quintic without zeros in the field of nine elements is irreducible. -/
theorem irreducible_quintic (h5 : R.natDegree = 5)
    (h : ∀ (K : Type) [Field K] [Algebra (ZMod 3) K] (x : K), x ^ 9 = x → aeval x R ≠ 0) :
    Irreducible R := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hR0 : R ≠ 0 := by rintro rfl; simp at h5
  have key : ∀ A B : (ZMod 3)[X], R = A * B → A.natDegree ≤ 2 → IsUnit A := by
    intro A B hAB hA
    by_contra hu
    obtain ⟨q, hq, hqA⟩ := WfDvdMonoid.exists_irreducible_factor hu
      (by rintro rfl; exact hR0 (by rw [hAB, zero_mul]))
    have hA0 : A ≠ 0 := by rintro rfl; exact hR0 (by rw [hAB, zero_mul])
    have h1 := natDegree_le_of_dvd hqA hA0
    have h2 := hq.natDegree_pos
    haveI : Fact (Irreducible q) := ⟨hq⟩
    have h3 : q ∣ X ^ 9 - X := by
      have : q.natDegree ∣ 2 := by
        have : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num
      have h4 := hq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 this
      rwa [Nat.card_zmod] at h4
    refine h (AdjoinRoot q) (AdjoinRoot.root q) ?_ ?_
    · have := AdjoinRoot.mk_eq_zero.2 h3
      rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at this
      exact this
    · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero, hAB]
      exact dvd_mul_of_dvd_left hqA B
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have hA0 : A ≠ 0 := by rintro rfl; exact hR0 (by rw [hAB, zero_mul])
    have hB0 : B ≠ 0 := by rintro rfl; exact hR0 (by rw [hAB, mul_zero])
    have := natDegree_mul hA0 hB0
    rw [← hAB, h5] at this
    rcases Nat.lt_or_ge 2 A.natDegree with h1 | h1
    · exact Or.inr (key B A (hAB.trans (mul_comm _ _)) (by omega))
    · exact Or.inl (key A B hAB h1)

theorem pow_four_of_pow_nine {K : Type} [Field K] {x : K} (h : x ^ 9 = x) (h0 : x ≠ 0) :
    x ^ 4 = 1 ∨ x ^ 4 = -1 := by
  have h1 : (x ^ 4 - 1) * (x ^ 4 + 1) = 0 := by
    apply mul_left_cancel₀ h0
    linear_combination h
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem three_eq_zero (K : Type*) [Ring K] [Algebra (ZMod 3) K] : (3 : K) = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  have := congrArg (algebraMap (ZMod 3) K) h
  rwa [map_ofNat, map_zero] at this

/-- The quintic of the third row. -/
theorem quintic_a : Irreducible (X ^ 5 + X ^ 4 - 1 : (ZMod 3)[X]) := by
  refine irreducible_quintic (by compute_degree!) fun K _ _ x hx h => ?_
  have h3 := three_eq_zero K
  have h' : x ^ 5 + x ^ 4 - 1 = 0 := by simpa using h
  have h0 : x ≠ 0 := by rintro rfl; norm_num at h'
  rcases pow_four_of_pow_nine hx h0 with h4 | h4
  · exact h0 (by linear_combination h' - (x + 1) * h4)
  · have h1 : x = 1 := by linear_combination -h' + (x + 1) * h4 - h3
    rw [h1] at h4
    exact one_ne_zero (α := K) (by linear_combination h3 - h4)

/-- The quintic of the fourth row. -/
theorem quintic_b : Irreducible (-X ^ 5 + X + 1 : (ZMod 3)[X]) := by
  refine irreducible_quintic (by compute_degree!) fun K _ _ x hx h => ?_
  have h3 := three_eq_zero K
  have h' : -x ^ 5 + x + 1 = 0 := by simpa using h
  have h0 : x ≠ 0 := by rintro rfl; norm_num at h'
  rcases pow_four_of_pow_nine hx h0 with h4 | h4
  · exact one_ne_zero (α := K) (by linear_combination h' + x * h4)
  · have h1 : x = 1 := by linear_combination -h' - x * h4 + x * h3
    rw [h1] at h4
    exact one_ne_zero (α := K) (by linear_combination h3 - h4)

theorem separable_cubic : (-(1 + X + X ^ 2 + X ^ 3) : (ZMod 3)[X]).Separable := by
  have h : (X ^ 4 - C 1 : (ZMod 3)[X]).Separable :=
    separable_X_pow_sub_C _ (by decide) (by decide)
  refine Separable.of_mul_right (f := 1 - X) ?_
  convert h using 1
  rw [C_1]; ring

end Quintic

/-- The factor of `g` modulo three left by the tail. -/
noncomputable def Rt (M : ℕ) : (ZMod 3)[X] :=
  if M % 3 = 2 then -1
  else if M % 3 = 0 ∧ Even M then -(1 + X + X ^ 2 + X ^ 3)
  else if M % 3 = 1 then X ^ 5 + X ^ 4 - 1
  else -X ^ 5 + X + 1

/-- The double sum over the tail. -/
theorem tail_sum {M : ℕ} (hM : 3 ≤ M) :
    ∑ j ∈ range (d M + 1), ∑ i ∈ range j,
      C ((row M i : ZMod 3) * row M j) * P (ZMod 3) (a M + i) (a M + j) =
      -(X ^ (2 * a M) * Rt M) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := three_eq_zero _
  have hc2 : C (2 : ZMod 3) = 2 := map_ofNat C 2
  have hc3 : C (3 : ZMod 3) = 3 := map_ofNat C 3
  have hP : ∀ i j, P (ZMod 3) (a M + i) (a M + j) = X ^ (2 * a M) * (X ^ (2 * i) *
      (∑ t ∈ range (j - i), X ^ t) * (C (((a M + j : ℕ) : ZMod 3) + 1) * X ^ (j - i) -
        C (((a M + i : ℕ) : ZMod 3) + 1))) := fun i j => by
    rw [P, Nat.add_sub_add_left, mul_add, pow_add]; ring
  simp only [hP, mul_left_comm (C _) (X ^ (2 * a M)), ← mul_sum]
  rw [← mul_neg]
  congr 1
  have ha : ((a M : ℕ) : ZMod 3) = ((a M % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod _ _).symm
  push_cast
  rw [ha]
  by_cases h2 : M % 3 = 2
  · have : a M % 3 = 1 := by unfold a d; rw [if_pos h2]; omega
    rw [this]
    simp only [d, row, Rt, if_pos h2, sum_range_succ, sum_range_zero]
    simp
    linear_combination (X - 1) * h3
  by_cases h0 : M % 3 = 0 ∧ Even M
  · have : a M % 3 = 1 := by unfold a d; rw [if_neg h2, if_pos h0]; omega
    rw [this]
    simp only [d, row, Rt, if_neg h2, if_pos h0, sum_range_succ, sum_range_zero]
    simp
    simp only [hc2, hc3]
    linear_combination (X ^ 3 + X ^ 2 - X - 1) * h3
  by_cases h1 : M % 3 = 1
  · have : a M % 3 = 1 := by unfold a d; rw [if_neg h2, if_neg h0]; omega
    rw [this]
    simp only [d, row, Rt, if_neg h2, if_neg h0, if_pos h1, sum_range_succ, sum_range_zero]
    simp
    simp only [hc2, hc3]
    linear_combination (7 * X ^ 5 + X ^ 4 + 6 * X ^ 3 - X ^ 2 - X - 3) * h3
  · have : a M % 3 = 0 := by unfold a d; rw [if_neg h2, if_neg h0]; omega
    rw [this]
    simp only [d, row, Rt, if_neg h2, if_neg h0, if_neg h1, sum_range_succ, sum_range_zero]
    simp
    simp only [hc2, hc3]
    linear_combination (5 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 - 2 * X ^ 2 + X - 1) * h3

end CF.P33
