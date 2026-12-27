module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring


@[expose] public section

/-! # P33 · The stationary factor as a sum over pairs

`S² H_p` is the polynomial `Hz`, and `Hz' = 2 X (X - 1) G` with `G = ∑_{i<j} w_i w_j P_{ij}`.
If one weight is odd, `G = 2 g` with `g` integral. The end coefficients of `G` are computed here. -/

namespace CF.P33

open Polynomial Finset

section Ring

variable {R : Type*} [CommRing R]

/-- The pair formula for a variance. -/
theorem pair_formula (w a : ℕ → R) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range j, w i * w j * (a i - a j) ^ 2 =
      (∑ j ∈ range n, w j) * (∑ j ∈ range n, w j * a j ^ 2) - (∑ j ∈ range n, w j * a j) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, sum_range_succ]
    have : ∑ i ∈ range n, w i * w n * (a i - a n) ^ 2 =
        w n * ∑ i ∈ range n, w i * a i ^ 2 - 2 * w n * a n * ∑ i ∈ range n, w i * a i +
          w n * a n ^ 2 * ∑ i ∈ range n, w i := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this]; ring

/-- The polynomial `P_{ij}` of the paper. -/
noncomputable def P (R : Type*) [CommRing R] (i j : ℕ) : R[X] :=
  X ^ (2 * i) * (∑ t ∈ range (j - i), X ^ t) * (C ((j : R) + 1) * X ^ (j - i) - C ((i : R) + 1))

/-- The mean polynomial with integer weights. -/
noncomputable def Fz (w : ℕ → R) (M : ℕ) : R[X] := ∑ j ∈ range (M + 1), C (w j) * X ^ j

/-- `S² H_p`. -/
noncomputable def Hz (w : ℕ → R) (M : ℕ) : R[X] :=
  X ^ 2 * (C (∑ j ∈ range (M + 1), w j) * (Fz w M).comp (X ^ 2) - Fz w M ^ 2)

/-- The stationary factor `G`. -/
noncomputable def G (w : ℕ → R) (M : ℕ) : R[X] :=
  ∑ j ∈ range (M + 1), ∑ i ∈ range j, C (w i * w j) * P R i j

theorem Hz_eq_pairs (w : ℕ → R) (M : ℕ) :
    Hz w M = ∑ j ∈ range (M + 1), ∑ i ∈ range j,
      C (w i) * C (w j) * (X ^ (i + 1) - X ^ (j + 1)) ^ 2 := by
  rw [pair_formula (fun j => C (w j)) (fun j => (X : R[X]) ^ (j + 1)), Hz, Fz, map_sum]
  have h1 : (∑ j ∈ range (M + 1), C (w j) * X ^ j).comp (X ^ 2) =
      ∑ j ∈ range (M + 1), C (w j) * ((X : R[X]) ^ j) ^ 2 := by
    rw [Polynomial.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_comp, C_comp, pow_comp, X_comp]; ring
  have h2 : ∑ j ∈ range (M + 1), C (w j) * ((X : R[X]) ^ (j + 1)) ^ 2 =
      X ^ 2 * ∑ j ∈ range (M + 1), C (w j) * ((X : R[X]) ^ j) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h3 : ∑ j ∈ range (M + 1), C (w j) * (X : R[X]) ^ (j + 1) =
      X * ∑ j ∈ range (M + 1), C (w j) * (X : R[X]) ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]; ring

theorem P_spec {i j : ℕ} (hij : i < j) :
    derivative (((X : R[X]) ^ (i + 1) - X ^ (j + 1)) ^ 2) = 2 * X * (X - 1) * P R i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hg : (∑ t ∈ range (d + 1), (X : R[X]) ^ t) * (X - 1) = X ^ (d + 1) - 1 := geom_sum_mul _ _
  have h1 : i + d + 1 - i = d + 1 := by omega
  rw [P, h1, derivative_pow]
  simp only [derivative_sub, derivative_X_pow, Nat.add_sub_cancel]
  have h2 : 2 * X * (X - 1) * (X ^ (2 * i) * (∑ t ∈ range (d + 1), (X : R[X]) ^ t) *
      (C (((i + d + 1 : ℕ) : R) + 1) * X ^ (d + 1) - C ((i : R) + 1))) =
      2 * X * X ^ (2 * i) * ((∑ t ∈ range (d + 1), (X : R[X]) ^ t) * (X - 1)) *
      (C (((i + d + 1 : ℕ) : R) + 1) * X ^ (d + 1) - C ((i : R) + 1)) := by ring
  rw [h2, hg]
  simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show 2 - 1 = 1 from rfl, pow_one, map_ofNat]
  ring

/-- **eq:pairG.** -/
theorem derivative_Hz (w : ℕ → R) (M : ℕ) :
    derivative (Hz w M) = 2 * X * (X - 1) * G w M := by
  rw [Hz_eq_pairs, G, map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← C_mul, derivative_C_mul, P_spec (mem_range.1 hi)]; ring

theorem P_map {R' : Type*} [CommRing R'] (φ : R →+* R') (i j : ℕ) : (P R i j).map φ = P R' i j := by
  simp [P, Polynomial.map_sum]

theorem G_map {R' : Type*} [CommRing R'] (φ : R →+* R') (w : ℕ → R) (M : ℕ) :
    (G w M).map φ = G (fun j => φ (w j)) M := by
  simp [G, Polynomial.map_sum, P_map]

theorem natDegree_P_le {i j : ℕ} (hij : i < j) : (P R i j).natDegree ≤ 2 * j - 1 := by
  have h1 : (∑ t ∈ range (j - i), (X : R[X]) ^ t).natDegree ≤ j - i - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun t ht =>
      (natDegree_X_pow_le t).trans (by have := mem_range.1 ht; omega)
  have h2 : (C ((j : R) + 1) * X ^ (j - i) - C ((i : R) + 1)).natDegree ≤ j - i :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) (by simp))
  have h3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_X_pow_le (R := R) (2 * i)) h1) h2
  exact h3.trans (by omega)

theorem coeff_P_zero {i j : ℕ} (hij : i < j) : (P R i j).coeff 0 = if i = 0 then -1 else 0 := by
  rw [coeff_zero_eq_eval_zero]
  simp only [P, eval_mul, eval_pow, eval_X, eval_finsetSum, eval_sub, eval_C]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [show i + d + 1 - i = d + 1 by omega, sum_range_succ']
  split_ifs with h
  · subst h; simp
  · simp [h]

/-- The coefficient of `X ^ (2 j - 1 - s)` for `s = 0, 1`. -/
theorem coeff_P_top {i j : ℕ} (hij : i < j) : (P R i j).coeff (2 * j - 1) = (j : R) + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [P, show i + d + 1 - i = d + 1 by omega, mul_assoc,
    show 2 * (i + d + 1) - 1 = (2 * d + 1) + 2 * i by omega, coeff_X_pow_mul, mul_sub, coeff_sub,
    ← mul_assoc, mul_comm (∑ t ∈ range (d + 1), (X : R[X]) ^ t) (C _), mul_assoc, coeff_C_mul,
    show 2 * d + 1 = d + (d + 1) by omega, coeff_mul_X_pow, coeff_mul_C]
  simp only [finsetSum_coeff, coeff_X_pow]
  rw [sum_eq_single d (fun b _ hb => if_neg hb.symm) (fun h => absurd (mem_range.2 (by omega)) h),
    sum_eq_zero fun b hb => if_neg (by have := mem_range.1 hb; omega)]
  simp

theorem coeff_P_next {i j : ℕ} (hij : i < j) :
    (P R i j).coeff (2 * j - 2) = if i + 1 = j then -(j : R) else (j : R) + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [P, show i + 0 + 1 - i = 1 by omega, if_pos (by omega), mul_assoc,
      show 2 * (i + 0 + 1) - 2 = 0 + 2 * i by omega, coeff_X_pow_mul]
    simp
  · rw [if_neg (by omega), P, show i + d + 1 - i = d + 1 by omega, mul_assoc,
      show 2 * (i + d + 1) - 2 = (2 * d) + 2 * i by omega, coeff_X_pow_mul, mul_sub, coeff_sub,
      ← mul_assoc, mul_comm (∑ t ∈ range (d + 1), (X : R[X]) ^ t) (C _), mul_assoc, coeff_C_mul,
      show 2 * d = (d - 1) + (d + 1) by omega, coeff_mul_X_pow, coeff_mul_C]
    simp only [finsetSum_coeff, coeff_X_pow]
    rw [sum_eq_single (d - 1) (fun b _ hb => if_neg hb.symm)
      (fun h => absurd (mem_range.2 (by omega)) h),
      sum_eq_zero fun b hb => if_neg (by have := mem_range.1 hb; omega)]
    simp

theorem coeff_P_one {i j : ℕ} (hij : i < j) :
    (P R i j).coeff 1 = if i = 0 then (if j = 1 then 2 else -1) else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [P, if_pos rfl]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [coeff_one]; norm_num
    · rw [if_neg (by omega)]
      simp only [mul_zero, pow_zero, one_mul, zero_add, Nat.sub_zero]
      rw [mul_sub, coeff_sub, ← mul_assoc, mul_comm (∑ t ∈ range (d + 1), (X : R[X]) ^ t) (C _),
        mul_assoc, coeff_C_mul, coeff_mul_X_pow', if_neg (by omega), coeff_mul_C]
      simp only [finsetSum_coeff, coeff_X_pow]
      rw [sum_eq_single 1 (fun b _ hb => if_neg hb.symm)
        (fun h => absurd (mem_range.2 (by omega)) h)]
      simp
  · rw [P, if_neg (by omega), mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

theorem coeff_G_zero (w : ℕ → R) (M : ℕ) :
    (G w M).coeff 0 = -(w 0 * (∑ j ∈ range (M + 1), w j - w 0)) := by
  simp only [G, finsetSum_coeff, coeff_C_mul]
  rw [sum_range_succ', sum_range_succ' w]
  have : ∀ j ∈ range M, ∑ i ∈ range (j + 1), w i * w (j + 1) * (P R i (j + 1)).coeff 0 =
      -(w 0 * w (j + 1)) := fun j _ => by
    rw [sum_range_succ', sum_eq_zero fun i hi => by
      rw [coeff_P_zero (by have := mem_range.1 hi; omega), if_neg (by omega), mul_zero],
      coeff_P_zero (by omega), if_pos rfl]
    ring
  rw [sum_congr rfl this]
  simp [mul_sum]

theorem coeff_G_one (w : ℕ → R) {M : ℕ} (hM : 1 ≤ M) :
    (G w M).coeff 1 = (G w M).coeff 0 + 3 * w 0 * w 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have key : ∀ j, 1 ≤ j → ∀ i ∈ range j, w i * w j * (P R i j).coeff 1 =
      w i * w j * (P R i j).coeff 0 + if i = 0 ∧ j = 1 then 3 * w 0 * w 1 else 0 := by
    intro j hj i hi
    rw [coeff_P_one (mem_range.1 hi), coeff_P_zero (mem_range.1 hi)]
    by_cases h0 : i = 0 <;> by_cases h1 : j = 1 <;> simp [h0, h1]
    ring
  simp only [G, finsetSum_coeff, coeff_C_mul]
  have h2 : ∀ j ∈ range (n + 1 + 1), ∑ i ∈ range j, w i * w j * (P R i j).coeff 1 =
      ∑ i ∈ range j, w i * w j * (P R i j).coeff 0 + if j = 1 then 3 * w 0 * w 1 else 0 := by
    intro j _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    rw [sum_congr rfl (key j hj), sum_add_distrib]
    congr 1
    by_cases h1 : j = 1
    · subst h1; simp
    · simp [h1]
  rw [sum_congr rfl h2, sum_add_distrib]
  simp

theorem natDegree_G_le (w : ℕ → R) (M : ℕ) : (G w M).natDegree ≤ 2 * M - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_P_le (mem_range.1 hi)).trans (by
      have := mem_range.1 hj; omega))

theorem coeff_G_top (w : ℕ → R) {M : ℕ} (hM : 1 ≤ M) :
    (G w M).coeff (2 * M - 1) = (M + 1) * w M * (∑ j ∈ range (M + 1), w j - w M) := by
  simp only [G, finsetSum_coeff, coeff_C_mul]
  rw [sum_range_succ, sum_eq_zero fun j hj => sum_eq_zero fun i hi => by
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_P_le (mem_range.1 hi)).trans_lt (by
      have := mem_range.1 hj; have := mem_range.1 hi; omega)), mul_zero], sum_range_succ w,
    sum_congr rfl fun i hi => by rw [coeff_P_top (mem_range.1 hi)], ← sum_mul, ← sum_mul]
  ring

theorem coeff_G_next (w : ℕ → R) {M : ℕ} (hM : 2 ≤ M) :
    (G w M).coeff (2 * M - 2) =
      (G w M).coeff (2 * M - 1) - (2 * M + 1) * w M * w (M - 1) := by
  rw [coeff_G_top w (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  simp only [G, finsetSum_coeff, coeff_C_mul]
  rw [sum_range_succ, sum_eq_zero fun j hj => sum_eq_zero fun i hi => by
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_P_le (mem_range.1 hi)).trans_lt (by
      have := mem_range.1 hj; have := mem_range.1 hi; omega)), mul_zero], sum_range_succ w,
    sum_range_succ (n := n), coeff_P_next (by omega), if_pos rfl,
    sum_congr rfl fun i hi => by
      rw [coeff_P_next (by have := mem_range.1 hi; omega),
        if_neg (by have := mem_range.1 hi; omega)], ← sum_mul, ← sum_mul, sum_range_succ w,
    Nat.add_sub_cancel]
  push_cast; ring

end Ring

/-- The integral half of `G`. -/
noncomputable def g (w : ℕ → ℤ) (M : ℕ) : ℤ[X] :=
  ∑ j ∈ range (M + 1), ∑ i ∈ range j, C (w i * w j / 2) * P ℤ i j

/-- Exactly one weight is odd. -/
theorem two_mul_g {w : ℕ → ℤ} {M r : ℕ} (h : ∀ j ≤ M, j ≠ r → (2 : ℤ) ∣ w j) :
    C 2 * g w M = G w M := by
  rw [g, G, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hj' := mem_range.1 hj
  have hi' := mem_range.1 hi
  rw [← mul_assoc, ← C_mul, Int.mul_ediv_cancel']
  by_cases hjr : j = r
  · exact dvd_mul_of_dvd_left (h i (by omega) (by omega)) _
  · exact dvd_mul_of_dvd_right (h j (by omega) hjr) _

end CF.P33
