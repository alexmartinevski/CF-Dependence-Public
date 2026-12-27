module

public import CF.P33.Weights
public import Mathlib.Tactic.Linarith


@[expose] public section

/-! # P33 · Lemma 3.2: the cost of the base law -/

namespace CF.P33

open Finset

/-- The base sum. -/
def Sb (M : ℕ) : ℕ := ∑ j ∈ range (M + 1), b M j

theorem prefix_sum (n : ℕ) :
    ∑ j ∈ range n, (if Even j then 12 else 6) = 9 * n + 3 * (n % 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split_ifs with h
    · have := Nat.even_iff.1 h; omega
    · have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 h); omega

theorem b_prefix {M j : ℕ} (hj : j < M - 3) : b M j = if Even j then 12 else 6 := by
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [b_zero, if_neg (by omega), if_pos (by decide)]
  · obtain ⟨-, -, hr3, hr4, hr5⟩ := r_facts (M := M) (by omega)
    obtain ⟨-, hd2, hd3⟩ := d_facts (M := M) (by omega)
    have hr : M - 3 ≤ r M := by
      rcases Nat.even_or_odd M with h | h
      · have := hr5 h; omega
      · have := hr4 h; omega
    obtain ⟨-, -, -, -, -, -, l7, -, -, l10, -, -⟩ := least_values
    have n1 : j ≠ r M := by omega
    have n2 : j ≠ r M + 1 := by omega
    have n3 : j < a M := by omega
    rw [b_interior h0 (by omega)]
    simp only [res2, res3, if_neg n1, if_neg n2, if_pos n3]
    split_ifs <;> assumption

theorem Sb_split {M : ℕ} (hM : 3 ≤ M) : Sb M =
    9 * (M - 3) + 3 * ((M - 3) % 2) + (b M (M - 3) + b M (M - 2) + b M (M - 1) + T M) := by
  rw [Sb, show M + 1 = (M - 3) + 4 by omega, sum_range_add,
    sum_congr rfl fun j hj => b_prefix (mem_range.1 hj), prefix_sum]
  simp only [sum_range_succ, sum_range_zero, zero_add, add_zero]
  rw [show M - 3 + 1 = M - 2 by omega, show M - 3 + 2 = M - 1 by omega,
    show M - 3 + 3 = M by omega, b_last (by omega)]

/-- The last three interior weights and the base sum for even `M`. -/
theorem Sb_even {M : ℕ} (hM : 3 ≤ M) (he : Even M) :
    Sb M = if M % 3 = 0 then 9 * M - 1 else 9 * M - 7 := by
  have he' := Nat.even_iff.1 he
  have hr : r M = M - 3 := by rw [r, if_neg (Nat.not_odd_iff_even.2 he)]
  have o1 : ¬ Even (M - 1) := by rw [Nat.even_iff]; omega
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := least_values
  have h1 : b M (M - 3) = least 2 1 (res3 M (M - 3)) := by
    rw [b_interior (by omega) (by omega), res2, if_pos hr.symm]
  have h2 : b M (M - 2) = least 4 2 (res3 M (M - 2)) := by
    rw [b_interior (by omega) (by omega), res2, if_neg (by omega), if_pos (by omega)]
  have h3 : b M (M - 1) = least 2 0 (res3 M (M - 1)) := by
    rw [b_interior (by omega) (by omega), res2, if_neg (by omega), if_neg (by omega), if_neg o1]
  rw [Sb_split hM, h1, h2, h3, T_even he]
  have hT := T_even he
  by_cases c2 : M % 3 = 2
  · have ha : a M = M - 1 := by rw [a, d, if_pos c2]
    have r1 : res3 M (M - 3) = 0 := by rw [res3, if_pos (by omega)]
    have r2 : res3 M (M - 2) = 0 := by rw [res3, if_pos (by omega)]
    have r3 : res3 M (M - 1) = 1 := by
      rw [res3, if_neg (by omega), ha, hT, row, if_pos c2]
    rw [r1, r2, r3, l1, l4, l11, if_neg (by omega)]; omega
  by_cases c0 : M % 3 = 0
  · have ha : a M = M - 2 := by rw [a, d, if_neg c2, if_pos ⟨c0, he⟩]
    have r1 : res3 M (M - 3) = 0 := by rw [res3, if_pos (by omega)]
    have r2 : res3 M (M - 2) = 1 := by
      rw [res3, if_neg (by omega), ha, hT, row, if_neg c2, if_pos ⟨c0, he⟩, if_neg (by omega)]
    have r3 : res3 M (M - 1) = 0 := by
      rw [res3, if_neg (by omega), ha, hT, row, if_neg c2, if_pos ⟨c0, he⟩, if_pos (by omega)]
    rw [r1, r2, r3, l1, l5, l10, if_pos c0]; omega
  · have c1 : M % 3 = 1 := by omega
    have c0' : ¬ (M % 3 = 0 ∧ Even M) := fun h => c0 h.1
    have ha : a M = M - 3 := by rw [a, d, if_neg c2, if_neg c0']
    have r1 : res3 M (M - 3) = 1 := by
      rw [res3, if_neg (by omega), ha, hT, row, if_neg c2, if_neg c0', if_pos c1, if_neg (by omega)]
    have r2 : res3 M (M - 2) = 1 := by
      rw [res3, if_neg (by omega), ha, hT, row, if_neg c2, if_neg c0', if_pos c1, if_neg (by omega)]
    have r3 : res3 M (M - 1) = 2 := by
      rw [res3, if_neg (by omega), ha, hT, row, if_neg c2, if_neg c0', if_pos c1, if_pos (by omega)]
    rw [r1, r2, r3, l2, l5, l12, if_neg c0]; omega

/-- The base sum for odd `M`. -/
theorem Sb_odd {M : ℕ} (hM : 3 ≤ M) (ho : Odd M) :
    Sb M + 27 = 9 * M + T M + (if M % 3 = 2 then (if T M % 3 = 1 then 25 else 17)
      else if M % 3 = 1 then (if T M % 3 = 1 then 7 else 23)
      else (if T M % 3 = 1 then 19 else 11)) := by
  have ho' := Nat.odd_iff.1 ho
  have hr : r M = M - 2 := by rw [r, if_pos ho]
  have o1 : Even (M - 3) := by rw [Nat.even_iff]; omega
  have hT3 : T 3 = 4 := by
    obtain ⟨c, hc, hc'⟩ := T_odd (M := 3) (by decide)
    have h5 : c ∣ 4 := ⟨T 3, by rw [mul_comm]; exact hc⟩
    have h6 := Nat.le_of_dvd (by norm_num) h5
    interval_cases c <;> omega
  have hT := T_mod_three M
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := least_values
  have h1 : b M (M - 3) = least 4 0 (res3 M (M - 3)) := by
    rcases hM.eq_or_lt with rfl | hM4
    · have hr3 : res3 3 0 = 1 := by
        rw [res3, if_neg (by decide), hT3]; decide
      rw [show 3 - 3 = 0 by rfl, hr3, l8, b_zero, if_pos rfl]
    · rw [b_interior (by omega) (by omega), res2, if_neg (by omega), if_neg (by omega), if_pos o1]
  have h2 : b M (M - 2) = least 2 1 (res3 M (M - 2)) := by
    rw [b_interior (by omega) (by omega), res2, if_pos hr.symm]
  have h3 : b M (M - 1) = least 4 2 (res3 M (M - 1)) := by
    rw [b_interior (by omega) (by omega), res2, if_neg (by omega), if_pos (by omega)]
  rw [Sb_split hM, h1, h2, h3]
  have c0' : ¬ (M % 3 = 0 ∧ Even M) := fun h => (Nat.not_even_iff_odd.2 ho) h.2
  by_cases c2 : M % 3 = 2
  · have ha : a M = M - 1 := by rw [a, d, if_pos c2]
    have r1 : res3 M (M - 3) = 0 := by rw [res3, if_pos (by omega)]
    have r2 : res3 M (M - 2) = 0 := by rw [res3, if_pos (by omega)]
    have r3 : res3 M (M - 1) = T M % 3 := by
      rw [res3, if_neg (by omega), row, if_pos c2, mul_one]
    rw [r1, r2, r3, l7, l1, if_pos c2]
    rcases hT with h | h <;> rw [h]
    · rw [l5, if_pos rfl]; omega
    · rw [l6, if_neg (by norm_num)]; omega
  have ha : a M = M - 3 := by rw [a, d, if_neg c2, if_neg c0']
  have hres : ∀ i, i < 3 → res3 M (M - 3 + i) = T M % 3 * row M i % 3 := fun i _ => by
    rw [res3, if_neg (by omega), ha, Nat.add_sub_cancel_left]
    exact (Nat.mod_mul_mod _ _ _).symm
  have r1 := hres 0 (by norm_num)
  have r2 := hres 1 (by norm_num)
  have r3 := hres 2 (by norm_num)
  rw [show M - 3 + 0 = M - 3 by omega] at r1
  rw [show M - 3 + 1 = M - 2 by omega] at r2
  rw [show M - 3 + 2 = M - 1 by omega] at r3
  rw [r1, r2, r3, if_neg c2]
  by_cases c1 : M % 3 = 1
  · have w0 : row M 0 = 1 := by rw [row, if_neg c2, if_neg c0', if_pos c1, if_neg (by norm_num)]
    have w1 : row M 1 = 1 := by rw [row, if_neg c2, if_neg c0', if_pos c1, if_neg (by norm_num)]
    have w2 : row M 2 = 2 := by rw [row, if_neg c2, if_neg c0', if_pos c1, if_pos rfl]
    rw [w0, w1, w2, if_pos c1]
    rcases hT with h | h <;> rw [h]
    · norm_num [l8, l2, l6]; omega
    · norm_num [l9, l3, l5]; omega
  · have w0 : row M 0 = 1 := by rw [row, if_neg c2, if_neg c0', if_neg c1, if_neg (by norm_num)]
    have w1 : row M 1 = 2 := by rw [row, if_neg c2, if_neg c0', if_neg c1, if_pos rfl]
    have w2 : row M 2 = 1 := by rw [row, if_neg c2, if_neg c0', if_neg c1, if_neg (by norm_num)]
    rw [w0, w1, w2, if_neg c1]
    rcases hT with h | h <;> rw [h]
    · norm_num [l8, l3, l5]; omega
    · norm_num [l9, l2, l6]; omega

/-- **Lemma 3.2.** -/
theorem basecost {M : ℕ} (hM : 3 ≤ M) :
    (Even M → Sb M ≤ 9 * M - 1) ∧ (Odd M → Sb M ≤ 9 * M - 2 + T M) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Sb_even hM h]; split_ifs <;> omega
  · have := Sb_odd hM h
    split_ifs at this <;> omega

/-- The odd part of `M + 1` is one or at least three. -/
theorem T_cases {M : ℕ} (ho : Odd M) : M + 1 = T M ∨ 3 * T M ≤ M + 1 := by
  obtain ⟨c, hc, hc'⟩ := T_odd ho
  rcases Nat.lt_or_ge c 3 with h | h
  · left; rw [hc, show c = 1 by omega, mul_one]
  · right; rw [hc, mul_comm]; exact Nat.mul_le_mul_left _ h

/-- **The base sum is at most `10 M - 3`**, with equality for `M = 2 ^ (2 j + 1) - 1`, `j ≥ 1`. -/
theorem Sb_le {M : ℕ} (hM : 3 ≤ M) : Sb M ≤ 10 * M - 3 := by
  rcases Nat.even_or_odd M with h | h
  · have := (basecost hM).1 h; omega
  · have h1 := Sb_odd hM h
    have h2 := Nat.odd_iff.1 h
    rcases T_cases h with h3 | h3 <;> split_ifs at h1 <;> omega

theorem Sb_eq_iff {M : ℕ} (hM : 3 ≤ M) :
    Sb M = 10 * M - 3 ↔ ∃ j, 1 ≤ j ∧ M = 2 ^ (2 * j + 1) - 1 := by
  constructor
  · intro h
    rcases Nat.even_or_odd M with he | ho
    · have := (basecost hM).1 he; omega
    · have h1 := Sb_odd hM ho
      have h2 := Nat.odd_iff.1 ho
      have h4 : M + 1 = T M ∧ T M % 3 = 2 := by
        have h5 := T_mod_three M
        rcases T_cases ho with h3 | h3 <;> split_ifs at h1 <;> omega
      have h5 := two_pow_mod_three (e M)
      rw [← T, h4.2] at h5
      have h6 : Odd (e M) := by
        by_contra h7
        rw [if_pos (Nat.not_odd_iff_even.1 h7)] at h5; omega
      obtain ⟨j, hj⟩ := h6
      refine ⟨j, ?_, ?_⟩
      · by_contra h7
        have h8 : T M = 2 := by rw [T, hj, show j = 0 by omega]; rfl
        omega
      · rw [← hj, ← T]; omega
  · rintro ⟨j, hj, hM'⟩
    have hpos : 0 < 2 ^ (2 * j) := by positivity
    have hp : M + 1 = 2 ^ (2 * j + 1) := by rw [pow_succ] at *; omega
    have ho : Odd M := ⟨2 ^ (2 * j) - 1, by rw [pow_succ] at hp; omega⟩
    have hT : T M = M + 1 := by
      rw [T, e, if_pos ho, hp, padicValNat.prime_pow]
    have h5 := two_pow_mod_three (2 * j + 1)
    rw [← hp, if_neg (Nat.not_even_iff_odd.2 ⟨j, rfl⟩)] at h5
    have h1 := Sb_odd hM ho
    rw [hT] at h1
    split_ifs at h1 <;> omega

end CF.P33
