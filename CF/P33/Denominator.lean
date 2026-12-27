module

public import CF.P33.BaseCost
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp


@[expose] public section

/-! # P33 · The least common denominator within the congruence class

Cancellation of a common factor in a larger vector of weights cannot produce a denominator below
the base sum, and only the base law attains it. -/

namespace CF.P33

open Finset

theorem b_le_twelve {M j : ℕ} (h1 : 1 ≤ j) (h2 : j < M) : b M j ≤ 12 := by
  rw [b_interior h1 h2]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := least_values
  have h3 := res3_lt M j
  generalize res3 M j = ρ at *
  rcases res2_mem M j with h | h | h | h <;> rw [h] <;> interval_cases ρ <;>
    simp only [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] <;> norm_num

theorem mul_mod_four {q y : ℕ} (hq : q % 2 = 1) (hy : y % 2 = 0) : q * y % 4 = y % 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m := ⟨y / 2, by omega⟩
  rw [show (2 * k + 1) * (2 * m) = 4 * (k * m) + 2 * m by ring]; omega

theorem mul_mod_two {q y : ℕ} (hq : q % 2 = 1) : q * y % 2 = y % 2 := by
  rw [Nat.mul_mod, hq, one_mul, Nat.mod_mod]

section

variable {M q : ℕ} {y z : ℕ → ℕ}

/-- The prescription at two survives division by an odd common factor. -/
theorem quotient_two (hq : q % 2 = 1) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < M)
    (h : q * y j = b M j + Lstep M * z j) : y j % (res2 M j).1 = (res2 M j).2 := by
  obtain ⟨⟨c8, hc8⟩, -, -⟩ := dvd_Lstep M
  have h3 := (b_spec h1 h2).2.1
  have h5 := mul_mod_two (y := y j) hq
  rw [hc8, mul_assoc] at h
  rcases res2_mem M j with h6 | h6 | h6 | h6 <;> rw [h6] at h3 ⊢ <;> simp only at h3 ⊢
  · omega
  · have h4 := mul_mod_four (y := y j) hq (by omega); omega
  · have h4 := mul_mod_four (y := y j) hq (by omega); omega
  · omega

/-- **Minimality of the base sum** among all vectors obtained from the class by division. -/
theorem quotient_sum (hM : 3 ≤ M) (h : ∀ j ≤ M, q * y j = b M j + Lstep M * z j) :
    Sb M ≤ ∑ j ∈ range (M + 1), y j ∧
      (∑ j ∈ range (M + 1), y j = Sb M → ∀ j ≤ M, y j = b M j) := by
  obtain ⟨-, ⟨c9, hc9⟩, -⟩ := dvd_Lstep M
  have hc := cong_class hM z
  obtain ⟨hr1, hr2, hr3, -, -⟩ := r_facts hM
  obtain ⟨hd1, hd2, hd3⟩ := d_facts hM
  have hT := T_mod_three M
  have hTp : 2 ≤ T M := by have := T_mod_two M; have : 0 < T M := pow_pos (by norm_num) _; omega
  have hq : q % 2 = 1 := by
    have h1 := hc.one
    rw [← h _ (by omega), Nat.mul_mod] at h1
    rcases Nat.mod_two_eq_zero_or_one q with h2 | h2
    · rw [h2] at h1; simp at h1
    · exact h2
  have h3 : ∀ j ≤ M, q % 3 * (y j % 3) % 3 = b M j % 3 := fun j hj => by
    have := h j hj
    rw [hc9] at this
    rw [← Nat.mul_mod, this, mul_assoc]; omega
  have hbM : b M M = T M := b_last (by omega)
  have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have h1 := h3 M le_rfl
    rw [hbM] at h1
    have : q % 3 ≠ 0 := fun h0 => by rw [h0] at h1; omega
    omega
  -- the endpoints
  have hend : ∀ j ≤ M, (j = 0 ∨ j = M) → ∃ x, y j = b M j * x ∧ 0 < x ∧ x % 2 = 1 ∧
      q % 3 * (x % 3) % 3 = 1 := by
    intro j hj hj'
    have hfac : ∃ u, Lstep M = b M j * (6 * u) := by
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := dvd_max M
      rcases hj' with h0 | h0
      · rw [h0, b_zero, Lstep]
        split_ifs
        · exact ⟨3 * u, by rw [hu]; ring⟩
        · exact ⟨u, by rw [hu]; ring⟩
      · rw [h0, hbM, Lstep]
        exact ⟨3 * v, by rw [hv]; ring⟩
    obtain ⟨u, hu⟩ := hfac
    have hbpos : 0 < b M j := by
      rcases hj' with h0 | h0
      · rw [h0, b_zero]; split_ifs <;> norm_num
      · rw [h0, hbM]; omega
    have h4 := h j hj
    rw [hu] at h4
    have hcop : Nat.Coprime (b M j) q := by
      have h2q : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
      have h3q : Nat.Coprime 3 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
      rcases hj' with h0 | h0
      · rw [h0, b_zero]
        split_ifs
        · exact (Nat.Coprime.mul_left h2q h2q : Nat.Coprime (2 * 2) q)
        · exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left h2q h2q) h3q : Nat.Coprime (2 * 2 * 3) q)
      · rw [h0, hbM, T]; exact Nat.Coprime.pow_left _ h2q
    obtain ⟨x, hx⟩ : b M j ∣ y j := hcop.dvd_of_dvd_mul_left
      ⟨1 + 6 * u * z j, by rw [h4]; ring⟩
    have h5 : q * x = 6 * (u * z j) + 1 := by
      apply Nat.eq_of_mul_eq_mul_left hbpos
      rw [hx] at h4; linarith
    have h6 := mul_mod_two (y := x) hq
    refine ⟨x, hx, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h5; omega, by omega, ?_⟩
    rw [← Nat.mul_mod]; omega
  have hypos : ∀ j ≤ M, 0 < y j := fun j hj => Nat.pos_of_ne_zero fun h0 => by
    have h1 := h j hj
    have h2 := hc.pos j hj
    rw [h0] at h1; omega
  rcases hq3 with h1 | h1
  · -- all residues survive
    have hge : ∀ j ≤ M, b M j ≤ y j := by
      intro j hj
      by_cases hj0 : j = 0 ∨ j = M
      · obtain ⟨x, hx, hx0, -⟩ := hend j hj hj0
        rw [hx]; exact Nat.le_mul_of_pos_right _ hx0
      · have h4 := h3 j hj
        have h5 := (b_spec (M := M) (j := j) (by omega) (by omega)).2.2
        have h6 := res3_lt M j
        rw [h1] at h4
        exact b_least (by omega) (by omega) (hypos j hj)
          (quotient_two hq (by omega) (by omega) (h j hj)) (by omega)
    refine ⟨sum_le_sum fun j hj => hge j (by have := mem_range.1 hj; omega), fun heq j hj => ?_⟩
    exact ((sum_eq_sum_iff_of_le fun j hj => hge j (by have := mem_range.1 hj; omega)).1 heq.symm j
      (mem_range.2 (by omega))).symm
  · -- the endpoints gain more than the tail can lose
    have key : Sb M < ∑ j ∈ range (M + 1), y j := by
      have hj : ∀ j ∈ range (M + 1), b M j + ((if j = 0 then 4 * b M 0 else 0) +
          if j = M then 4 * T M else 0) ≤ y j + if j ∈ Ico (max (a M) 1) M then 11 else 0 := by
        intro j hj
        have hj' : j ≤ M := by have := mem_range.1 hj; omega
        by_cases hj0 : j = 0 ∨ j = M
        · obtain ⟨x, hx, hx0, hx2, hx3⟩ := hend j hj' hj0
          have hx5 : 5 ≤ x := by rw [h1] at hx3; omega
          have h4 := Nat.mul_le_mul_left (b M j) hx5
          rw [← hx] at h4
          rcases hj0 with h0 | h0
          · rw [if_pos h0, if_neg (by omega)]; rw [h0] at h4 ⊢; omega
          · rw [if_neg (by omega), if_pos h0]; rw [h0, hbM] at h4 ⊢; omega
        · rw [if_neg (by omega), if_neg (by omega)]
          have h7 := hypos j hj'
          by_cases h4 : j ∈ Ico (max (a M) 1) M
          · rw [if_pos h4]
            have := b_le_twelve (M := M) (j := j) (by omega) (by omega); omega
          · rw [if_neg h4]
            rw [mem_Ico] at h4
            have h5 : res3 M j = 0 := by rw [res3, if_pos (by omega)]
            have h6 := (b_spec (M := M) (j := j) (by omega) (by omega)).2.2
            have h8 := h3 j hj'
            rw [h1, h6, h5] at h8
            have := b_least (by omega) (by omega) h7
              (quotient_two hq (by omega) (by omega) (h j hj')) (by omega)
            omega
      have h4 := sum_le_sum hj
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
        if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega)), ← sum_filter,
        filter_mem_eq_inter, inter_eq_right.2 (fun j hj => mem_range.2 (by
          have := (mem_Ico.1 hj).2; omega)), sum_const, Nat.card_Ico, smul_eq_mul, ← Sb, b_zero] at h4
      rcases hM.eq_or_lt with rfl | hM4
      · have : T 3 = 4 := by
          have h5 := (d_facts (M := 3) le_rfl)
          obtain ⟨c, hc, hc'⟩ := T_odd (M := 3) (by decide)
          have h5 : c ∣ 4 := ⟨T 3, by rw [mul_comm]; exact hc⟩
          have h6 := Nat.le_of_dvd (by norm_num) h5
          interval_cases c <;> omega
        rw [if_pos rfl, this] at h4; omega
      · rw [if_neg (by omega)] at h4; omega
    exact ⟨key.le, fun h => absurd h key.ne'⟩

end

/-- The law with weights `w`. -/
noncomputable def pw (w : ℕ → ℕ) (M : ℕ) (j : ℕ) : ℝ := (w j : ℝ) / ((∑ i ∈ range (M + 1), w i : ℕ) : ℝ)

/-- The least common denominator of a rational law. -/
noncomputable def denom (M : ℕ) (p : ℕ → ℝ) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∀ j ≤ M, ∃ c : ℤ, (h : ℝ) * p j = c}

/-- Every common denominator of a class law is at least the base sum. -/
theorem denominator_ge {M : ℕ} (hM : 3 ≤ M) (z : ℕ → ℕ) {h : ℕ} (hh : 0 < h)
    (hc : ∀ j ≤ M, ∃ c : ℤ, (h : ℝ) * pw (fun j => b M j + Lstep M * z j) M j = c) :
    Sb M ≤ h ∧ (h = Sb M → ∀ j ≤ M, pw (fun j => b M j + Lstep M * z j) M j = pw (b M) M j) := by
  set w := fun j => b M j + Lstep M * z j
  set S := ∑ i ∈ range (M + 1), w i with hS
  have hcong := cong_class hM z
  have hSpos : 0 < S := sum_pos (fun j hj => hcong.pos j (by have := mem_range.1 hj; omega)) (by simp)
  have hS0 : (S : ℝ) ≠ 0 := by exact_mod_cast hSpos.ne'
  have hc' : ∀ j ≤ M, ∃ c : ℕ, h * w j = c * S := by
    intro j hj
    obtain ⟨c, hc⟩ := hc j hj
    have h1 : (h : ℝ) * w j = c * S := by
      rw [← hc, pw, ← hS]; field_simp
    have h2 : (h * w j : ℤ) = c * S := by exact_mod_cast h1
    have h3 : 0 ≤ c := by
      by_contra hneg
      have : c * (S : ℤ) < 0 := mul_neg_of_neg_of_pos (by omega) (by exact_mod_cast hSpos)
      have : (0 : ℤ) ≤ h * w j := by positivity
      omega
    exact ⟨c.toNat, by zify; rw [Int.toNat_of_nonneg h3]; exact h2⟩
  choose! c hc using hc'
  obtain ⟨g, h', q, hg, hcop, hh', hq⟩ := Nat.exists_coprime' (m := h) (n := S) (Nat.gcd_pos_of_pos_left _ hh)
  have h1 : ∀ j ≤ M, ∃ y, w j = q * y ∧ c j = h' * y := by
    intro j hj
    have h2 : h' * w j = c j * q := by
      have h3 := hc j hj
      rw [hh', hq] at h3
      apply Nat.eq_of_mul_eq_mul_right hg
      linarith
    obtain ⟨y, hy⟩ : q ∣ w j := hcop.symm.dvd_of_dvd_mul_left ⟨c j, by rw [h2]; ring⟩
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hq; omega
    refine ⟨y, hy, ?_⟩
    rw [hy] at h2
    apply Nat.eq_of_mul_eq_mul_right hq0
    linarith
  choose! y hy hcy using h1
  have hsum : ∑ j ∈ range (M + 1), y j = g := by
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hq; omega
    apply Nat.eq_of_mul_eq_mul_left hq0
    rw [mul_sum, mul_comm q g, mul_comm g q] at *
    rw [← sum_congr rfl fun j hj => hy j (by have := mem_range.1 hj; omega), ← hS, hq]
  obtain ⟨h2, h3⟩ := quotient_sum (q := q) (y := y) (z := z) hM fun j hj => (hy j hj).symm
  have hh0 : 0 < h' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hh'; omega
  have h4 : g ≤ h := by rw [hh']; exact Nat.le_mul_of_pos_left _ hh0
  refine ⟨by omega, fun heq j hj => ?_⟩
  have h5 := h3 (by omega)
  have h6 : g = Sb M := by omega
  have hq0 : (q : ℝ) ≠ 0 := by
    have : q ≠ 0 := fun h0 => by rw [h0] at hq; omega
    exact_mod_cast this
  have hg0 : ((Sb M : ℕ) : ℝ) ≠ 0 := by rw [← h6]; exact_mod_cast hg.ne'
  show (w j : ℝ) / (S : ℝ) = (b M j : ℝ) / ((Sb M : ℕ) : ℝ)
  rw [hy j hj, h5 j hj, hq, h6]
  push_cast
  field_simp

theorem Sb_pos {M : ℕ} (hM : 3 ≤ M) : 0 < Sb M := by
  have h := (cong_class hM fun _ => 0).pos 0 (by omega)
  rw [Sb, sum_range_succ']
  simp only [mul_zero, add_zero] at h
  omega

/-- The base law has least common denominator `S_b`. -/
theorem denom_base {M : ℕ} (hM : 3 ≤ M) : denom M (pw (b M) M) = Sb M := by
  have h0 : (fun j => b M j + Lstep M * (fun _ => 0) j) = b M := by funext j; simp
  have hS : ((Sb M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Sb_pos hM).ne'
  have hmem : Sb M ∈ {h : ℕ | 0 < h ∧ ∀ j ≤ M, ∃ c : ℤ, (h : ℝ) * pw (b M) M j = c} :=
    ⟨Sb_pos hM, fun j _ => ⟨b M j, by
      show ((Sb M : ℕ) : ℝ) * ((b M j : ℝ) / ((Sb M : ℕ) : ℝ)) = _
      field_simp; push_cast; rfl⟩⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have h3 := (denominator_ge hM (fun _ => 0) h1 (by rw [h0]; exact h2)).1
  exact h3

/-- **The least denominator within the class** is `S_b`, attained only by the base law. -/
theorem denom_class {M : ℕ} (hM : 3 ≤ M) (z : ℕ → ℕ) :
    Sb M ≤ denom M (pw (fun j => b M j + Lstep M * z j) M) ∧
      (denom M (pw (fun j => b M j + Lstep M * z j) M) = Sb M ↔
        ∀ j ≤ M, pw (fun j => b M j + Lstep M * z j) M j = pw (b M) M j) := by
  set w := fun j => b M j + Lstep M * z j
  set S := ∑ i ∈ range (M + 1), w i with hS
  have hSpos : 0 < S := sum_pos (fun j hj =>
    (cong_class hM z).pos j (by have := mem_range.1 hj; omega)) (by simp)
  have hS0 : (S : ℝ) ≠ 0 := by exact_mod_cast hSpos.ne'
  have hmem : S ∈ {h : ℕ | 0 < h ∧ ∀ j ≤ M, ∃ c : ℤ, (h : ℝ) * pw w M j = c} :=
    ⟨hSpos, fun j _ => ⟨w j, by rw [pw, ← hS]; field_simp; push_cast; rfl⟩⟩
  obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨_, hmem⟩
  obtain ⟨h3, h4⟩ := denominator_ge hM z h1 h2
  refine ⟨h3, fun h => h4 h, fun h => ?_⟩
  rw [← denom_base hM, denom, denom]
  congr 1
  ext n
  simp only [Set.mem_setOf_eq]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [h j hj]

end CF.P33
