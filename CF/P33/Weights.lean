module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.IntervalCases


@[expose] public section

/-! # P33 · The weights and their congruence class

The base vector `b` is defined by the prescriptions of the paper: at an interior index it is the
least positive integer with the given residues modulo `2` or `4` and modulo `3`. -/

namespace CF.P33

open Finset

/-- The exponent of the last weight. -/
def e (M : ℕ) : ℕ := if Odd M then padicValNat 2 (M + 1) else 2

/-- The last weight `T`, a power of two. -/
def T (M : ℕ) : ℕ := 2 ^ e M

/-- The largest odd `r` with `r + 1 < M`. -/
def r (M : ℕ) : ℕ := if Odd M then M - 2 else M - 3

/-- The length of the tail at three. -/
def d (M : ℕ) : ℕ := if M % 3 = 2 then 1 else if M % 3 = 0 ∧ Even M then 2 else 3

/-- The start of the tail at three. -/
def a (M : ℕ) : ℕ := M - d M

/-- The rows `(1,1)`, `(1,0,1)`, `(1,1,2,1)`, `(1,2,1,1)` of the table. -/
def row (M i : ℕ) : ℕ :=
  if M % 3 = 2 then 1
  else if M % 3 = 0 ∧ Even M then (if i = 1 then 0 else 1)
  else if M % 3 = 1 then (if i = 2 then 2 else 1)
  else (if i = 1 then 2 else 1)

/-- The prescribed residue modulo three. -/
def res3 (M j : ℕ) : ℕ := if j < a M then 0 else T M * row M (j - a M) % 3

/-- Modulus and residue of the prescription at two. -/
def res2 (M j : ℕ) : ℕ × ℕ :=
  if j = r M then (2, 1) else if j = r M + 1 then (4, 2) else if Even j then (4, 0) else (2, 0)

/-- The least `n` with `1 ≤ n ≤ 12` satisfying both prescriptions. -/
def least (q t ρ : ℕ) : ℕ :=
  ((List.range 13).find? fun n => 0 < n && n % q == t && n % 3 == ρ).getD 0

/-- The base vector of the paper. -/
def b (M j : ℕ) : ℕ :=
  if j = 0 then (if M = 3 then 4 else 12)
  else if j = M then T M
  else least (res2 M j).1 (res2 M j).2 (res3 M j)

theorem res2_mem (M j : ℕ) :
    res2 M j = (2, 1) ∨ res2 M j = (4, 2) ∨ res2 M j = (4, 0) ∨ res2 M j = (2, 0) := by
  unfold res2; split_ifs <;> simp

theorem res3_lt (M j : ℕ) : res3 M j < 3 := by
  unfold res3; split_ifs
  · norm_num
  · exact Nat.mod_lt _ (by norm_num)

theorem least_values : least 2 1 0 = 3 ∧ least 2 1 1 = 1 ∧ least 2 1 2 = 5 ∧ least 4 2 0 = 6 ∧
    least 4 2 1 = 10 ∧ least 4 2 2 = 2 ∧ least 4 0 0 = 12 ∧ least 4 0 1 = 4 ∧ least 4 0 2 = 8 ∧
    least 2 0 0 = 6 ∧ least 2 0 1 = 4 ∧ least 2 0 2 = 2 := by decide

/-- The definition of an interior weight: least positive solution of the two congruences. -/
theorem least_isLeast (M j : ℕ) :
    IsLeast {n | 0 < n ∧ n % (res2 M j).1 = (res2 M j).2 ∧ n % 3 = res3 M j}
      (least (res2 M j).1 (res2 M j).2 (res3 M j)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := least_values
  have h3 := res3_lt M j
  generalize res3 M j = ρ at *
  rcases res2_mem M j with h | h | h | h <;> rw [h] <;> interval_cases ρ <;>
    simp only [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] <;>
  · refine ⟨by norm_num, ?_⟩
    rintro n ⟨h1, h2, h3⟩
    omega

theorem b_interior {M j : ℕ} (h1 : 1 ≤ j) (h2 : j < M) :
    b M j = least (res2 M j).1 (res2 M j).2 (res3 M j) := by
  rw [b, if_neg (by omega), if_neg (by omega)]

/-- The two prescriptions at an interior index. -/
theorem b_spec {M j : ℕ} (h1 : 1 ≤ j) (h2 : j < M) :
    0 < b M j ∧ b M j % (res2 M j).1 = (res2 M j).2 ∧ b M j % 3 = res3 M j := by
  rw [b_interior h1 h2]; exact (least_isLeast M j).1

theorem b_least {M j n : ℕ} (h1 : 1 ≤ j) (h2 : j < M) (hn : 0 < n)
    (hn2 : n % (res2 M j).1 = (res2 M j).2) (hn3 : n % 3 = res3 M j) : b M j ≤ n := by
  rw [b_interior h1 h2]; exact (least_isLeast M j).2 ⟨hn, hn2, hn3⟩

theorem b_zero {M : ℕ} : b M 0 = if M = 3 then 4 else 12 := by simp [b]

theorem b_last {M : ℕ} (hM : 1 ≤ M) : b M M = T M := by
  rw [b, if_neg (by omega), if_pos rfl]

theorem e_pos {M : ℕ} : 1 ≤ e M := by
  unfold e
  split_ifs with h
  · exact one_le_padicValNat_of_dvd (by omega) (by obtain ⟨k, rfl⟩ := h; exact ⟨k + 1, by ring⟩)
  · norm_num

theorem T_even {M : ℕ} (h : Even M) : T M = 4 := by
  rw [T, e, if_neg (Nat.not_odd_iff_even.2 h)]; rfl

theorem T_odd {M : ℕ} (h : Odd M) : ∃ c, M + 1 = T M * c ∧ c % 2 = 1 := by
  rw [T, e, if_pos h]
  obtain ⟨c, hc⟩ := pow_padicValNat_dvd (p := 2) (n := M + 1)
  refine ⟨c, hc, ?_⟩
  by_contra hcon
  obtain ⟨k, rfl⟩ : 2 ∣ c := by omega
  have h1 : 2 ^ (padicValNat 2 (M + 1) + 1) ∣ M + 1 := ⟨k, by rw [pow_succ, mul_assoc]; exact hc⟩
  exact pow_succ_padicValNat_not_dvd (p := 2) (by omega) h1

theorem T_mod_three (M : ℕ) : T M % 3 = 1 ∨ T M % 3 = 2 := by
  unfold T
  induction e M with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem T_mod_two (M : ℕ) : T M % 2 = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (e_pos (M := M))
  rw [T, hk, pow_add]; omega

/-- A power of two is `1` or `2` modulo three according to the parity of the exponent. -/
theorem two_pow_mod_three (n : ℕ) : 2 ^ n % 3 = if Even n then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : Even n
    · rw [if_pos h, if_neg (by rw [Nat.even_add_one]; exact not_not.2 h)]
    · rw [if_neg h, if_pos (by rw [Nat.even_add_one]; exact h)]

/-- The common step of the congruence class. -/
def Lstep (M : ℕ) : ℕ := 9 * max 8 (2 * T M)

/-- The congruences used in the arithmetic argument. -/
structure Cong (M : ℕ) (w : ℕ → ℕ) : Prop where
  pos : ∀ j ≤ M, 0 < w j
  zero : w 0 % 8 = 4
  one : w (r M) % 2 = 1
  next : w (r M + 1) % 4 = 2
  even : ∀ j ≤ M, j ≠ r M → w j % 2 = 0
  four : ∀ j ≤ M, j ≠ r M + 1 → Even j → w j % 4 = 0
  top : ∃ u, w M = T M * u ∧ u % 2 = 1
  zero3 : 4 ≤ M → w 0 % 9 = 3
  head : ∀ j < a M, w j % 3 = 0
  tail : ∀ i ≤ d M, w (a M + i) % 3 = T M * row M i % 3

theorem dvd_max (M : ℕ) : 8 ∣ max 8 (2 * T M) ∧ 2 * T M ∣ max 8 (2 * T M) := by
  constructor
  · rcases le_total 8 (2 * T M) with h | h
    · rw [max_eq_right h, T, ← pow_succ'] at *
      exact pow_dvd_pow 2 (m := 3) (by
        by_contra hcon
        have : 2 ^ (e M + 1) < 2 ^ 3 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega)
    · rw [max_eq_left h]
  · rcases le_total 8 (2 * T M) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, T, ← pow_succ'] at *
      exact pow_dvd_pow 2 (n := 3) (by
        by_contra hcon
        have : 2 ^ 3 < 2 ^ (e M + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega)

theorem dvd_Lstep (M : ℕ) : 8 ∣ Lstep M ∧ 9 ∣ Lstep M ∧ 2 * T M ∣ Lstep M :=
  ⟨Dvd.dvd.mul_left (dvd_max M).1 9, ⟨_, rfl⟩, Dvd.dvd.mul_left (dvd_max M).2 9⟩

theorem r_facts {M : ℕ} (hM : 3 ≤ M) :
    Odd (r M) ∧ 1 ≤ r M ∧ r M + 1 < M ∧ (Odd M → r M + 2 = M) ∧ (Even M → r M + 3 = M) := by
  unfold r
  rcases Nat.even_or_odd M with h | h
  · rw [if_neg (Nat.not_odd_iff_even.2 h)]
    have h' := h
    obtain ⟨k, rfl⟩ := h
    exact ⟨⟨k - 2, by omega⟩, by omega, by omega,
      fun h => absurd h' (Nat.not_even_iff_odd.2 h), by omega⟩
  · rw [if_pos h]
    have h' := h
    obtain ⟨k, rfl⟩ := h
    exact ⟨⟨k - 1, by omega⟩, by omega, by omega, by omega,
      fun h => absurd h' (Nat.not_odd_iff_even.2 h)⟩

theorem d_facts {M : ℕ} (hM : 3 ≤ M) : 1 ≤ d M ∧ d M ≤ 3 ∧ a M + d M = M := by
  unfold a d; split_ifs <;> omega

theorem a_zero_iff {M : ℕ} (hM : 3 ≤ M) : a M = 0 ↔ M = 3 := by
  unfold a d
  constructor
  · intro h
    split_ifs at h with h1 h2 <;> omega
  · rintro rfl; decide

theorem row_ends (M : ℕ) : row M 0 = 1 ∧ row M (d M) = 1 := by
  unfold row d
  split_ifs <;> simp_all

/-- **The class of the paper satisfies its congruences.** -/
theorem cong_class {M : ℕ} (hM : 3 ≤ M) (z : ℕ → ℕ) : Cong M fun j => b M j + Lstep M * z j := by
  obtain ⟨⟨c8, hc8⟩, ⟨c9, hc9⟩, ⟨c2, hc2⟩⟩ := dvd_Lstep M
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := r_facts hM
  obtain ⟨hd1, hd2, hd3⟩ := d_facts hM
  have m8 : ∀ x y q, (q = 2 ∨ q = 4 ∨ q = 8) → (x + Lstep M * y) % q = x % q := fun x y q hq => by
    rw [hc8, mul_assoc]; rcases hq with rfl | rfl | rfl <;> omega
  have m9 : ∀ x y q, (q = 3 ∨ q = 9) → (x + Lstep M * y) % q = x % q := fun x y q hq => by
    rw [hc9, mul_assoc]; rcases hq with rfl | rfl <;> omega
  have hT2 := T_mod_two M
  have h0r : (0 : ℕ) ≠ r M := by omega
  have ht := row_ends M
  have b0 : b M 0 % 8 = 4 ∧ 0 < b M 0 := by rw [b_zero]; split_ifs <;> norm_num
  have hTpos : 0 < T M := pow_pos (by norm_num) _
  have hint : ∀ j, 1 ≤ j → j < M → (j = r M → b M j % 2 = 1) ∧ (j = r M + 1 → b M j % 4 = 2) ∧
      (j ≠ r M → b M j % 2 = 0) ∧ (j ≠ r M → j ≠ r M + 1 → Even j → b M j % 4 = 0) := by
    intro j h1 h2
    have h3 := (b_spec h1 h2).2.1
    unfold res2 at h3
    split_ifs at h3 with h4 h5 h6 <;> simp only at h3
    · exact ⟨fun _ => h3, by omega, by omega, by omega⟩
    · exact ⟨by omega, fun _ => h3, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega, fun _ _ _ => h3⟩
    · exact ⟨by omega, by omega, fun _ => h3, fun _ _ h => absurd h h6⟩
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, fun j hj hjr => ?_, fun j hj hjr he => ?_, ?_, fun hM4 => ?_,
    fun j hj => ?_, fun i hi => ?_⟩
  · refine Nat.add_pos_left ?_ _
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · exact b0.2
    rcases Nat.lt_or_ge j M with h2 | h2
    · exact (b_spec h1 h2).1
    · rw [show j = M by omega, b_last (by omega)]; exact hTpos
  · rw [m8 _ _ _ (by simp)]; exact b0.1
  · rw [m8 _ _ _ (by simp)]; exact (hint _ hr2 (by omega)).1 rfl
  · rw [m8 _ _ _ (by simp)]; exact (hint _ (by omega) hr3).2.1 rfl
  · rw [m8 _ _ _ (by simp)]
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · omega
    rcases Nat.lt_or_ge j M with h2 | h2
    · exact (hint j h1 h2).2.2.1 hjr
    · rw [show j = M by omega, b_last (by omega)]; exact hT2
  · rw [m8 _ _ _ (by simp)]
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · omega
    rcases Nat.lt_or_ge j M with h2 | h2
    · refine (hint j h1 h2).2.2.2 (fun h => ?_) hjr he
      rw [h] at he; exact (Nat.not_even_iff_odd.2 hr1) he
    · have : j = M := by omega
      subst this
      rw [b_last (by omega), T_even he]
  · refine ⟨1 + 2 * (c2 * z M), ?_, by omega⟩
    rw [b_last (by omega), hc2]; ring
  · rw [m9 _ _ _ (by simp), b_zero, if_neg (by omega)]
  · rw [m9 _ _ _ (by simp)]
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · have : M ≠ 3 := fun h => by rw [(a_zero_iff hM).2 h] at hj; omega
      rw [b_zero, if_neg this]
    · rw [(b_spec h1 (by omega)).2.2, res3, if_pos hj]
  · rw [m9 _ _ _ (by simp)]
    rcases Nat.lt_or_ge (a M + i) M with h2 | h2
    · rcases Nat.eq_zero_or_pos (a M + i) with h0 | h1
      · have h3 : M = 3 := (a_zero_iff hM).1 (by omega)
        subst h3
        obtain rfl : i = 0 := by omega
        have hT3 : T 3 = 4 := by
          obtain ⟨c, hc, hc'⟩ := T_odd (M := 3) (by decide)
          have h5 : c ∣ 4 := ⟨T 3, by rw [mul_comm]; exact hc⟩
          have h6 := Nat.le_of_dvd (by norm_num) h5
          interval_cases c <;> omega
        rw [hT3]; decide
      · rw [(b_spec h1 h2).2.2, res3, if_neg (by omega), Nat.add_sub_cancel_left]
    · rw [show a M + i = M by omega, b_last (by omega), show i = d M by omega, ht.2, mul_one]

end CF.P33
