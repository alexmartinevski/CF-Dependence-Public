module

public import CF.P33.Main
public import CF.P33.Variance


@[expose] public section

/-! # P33 · Theorem 1.3, Proposition 7.2 and Corollary 7.3 -/

namespace CF.P33

open Finset

variable {M : ℕ} {p q : ℕ → ℝ}

/-- Membership in the congruence class `𝒜_M`. -/
def InClass (M : ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℕ, p = pw (fun j => b M j + Lstep M * z j) M

theorem InClass.good (hM : 3 ≤ M) (h : InClass M p) : Good M p := by
  obtain ⟨z, rfl⟩ := h; exact (cong_class hM z).good hM

/-! ### The extremal pair on the closed simplex -/

/-- The mixture `(1 - t) e₀ + t e_M`. -/
def ends (M : ℕ) (t : ℝ) (j : ℕ) : ℝ := if j = 0 then 1 - t else if j = M then t else 0

theorem two_sum (hM : 1 ≤ M) {f : ℕ → ℝ} (h : ∀ j, j ≠ 0 → j ≠ M → f j = 0) :
    ∑ j ∈ range (M + 1), f j = f 0 + f M := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ', sum_eq_zero fun j hj => h _ (by omega) (by
    have := mem_range.1 hj; omega), zero_add]

theorem ends_zero (M : ℕ) (t : ℝ) : ends M t 0 = 1 - t := if_pos rfl

theorem ends_last (hM : 1 ≤ M) (t : ℝ) : ends M t M = t := by
  rw [ends, if_neg (by omega), if_pos rfl]

theorem ends_other {j : ℕ} (h0 : j ≠ 0) (h1 : j ≠ M) (t : ℝ) : ends M t j = 0 := by
  rw [ends, if_neg h0, if_neg h1]

theorem E_ends (hM : 1 ≤ M) (t : ℝ) (f : ℕ → ℝ) : E M (ends M t) f = (1 - t) * f 0 + t * f M := by
  rw [E, two_sum hM fun j h0 h1 => by rw [ends_other h0 h1, zero_mul], ends_zero, ends_last hM]

theorem law_ends (hM : 1 ≤ M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Law M (ends M t) where
  nonneg := fun j _ => by unfold ends; split_ifs <;> linarith
  sum := by
    have := E_ends hM t fun _ => 1
    simpa [E] using this

theorem TV_ends (hM : 1 ≤ M) {t : ℝ} (h0 : 0 ≤ t) : TV M (ends M t) (ends M 0) = t := by
  rw [TV, two_sum hM fun j h0 h1 => by rw [ends_other h0 h1, ends_other h0 h1]; simp, ends_zero,
    ends_zero, ends_last hM, ends_last hM, show 1 - t - (1 - 0) = -t by ring, abs_neg, sub_zero,
    abs_of_nonneg h0]
  ring

theorem D_ends_zero (hM : 1 ≤ M) : D M (ends M 0) = 0 := by
  refine le_antisymm (D_le fun u _ _ => ?_) (D_nonneg _ _)
  rw [H, Fp, Fp, E_ends hM, E_ends hM]; simp

theorem D_ends_ge (hM : 1 ≤ M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    CM M * (t * (1 - t)) ≤ D M (ends M t) := by
  have h2 := H_le_D (M := M) (p := ends M t) (u0_pos M).le (u0_lt_one hM).le
  refine le_of_eq_of_le ?_ h2
  rw [H_eq_Vr (law_ends hM h0 h1) hM (u0_pos M) (u0_lt_one hM), ← CM_eq hM, Vr, E_ends hM, E_ends hM]
  have h3 : 1 - u0 M ^ M ≠ 0 := (sub_pos.2 (pow_lt_one₀ (u0_pos M).le (u0_lt_one hM) (by omega))).ne'
  have h4 : Yn M (u0 M) 0 = 1 := by rw [Yn, pow_zero, div_self h3]
  have h5 : Yn M (u0 M) M = 0 := by rw [Yn, sub_self, zero_div]
  rw [h4, h5]; ring

/-- **Theorem 1.3 on the closed simplex**: the supremum is attained. -/
theorem modulus_simplex (hM : 1 ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p q, Law M p ∧ Law M q ∧ TV M p q ≤ ε ∧ x = |D M p - D M q|}
      (CM M * beta ε) := by
  have h1 : min ε (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  have h2 : 0 ≤ min ε (1 / 2) := le_min hε (by norm_num)
  constructor
  · refine ⟨_, _, law_ends hM h2 (by linarith), law_ends hM le_rfl zero_le_one, ?_, ?_⟩
    · rw [TV_ends hM h2]; exact min_le_left _ _
    · have h3 := D_ends_ge hM h2 (by linarith)
      have h4 := D_sub_le hM (law_ends hM h2 (by linarith)) (law_ends hM le_rfl zero_le_one)
      rw [TV_ends hM h2, D_ends_zero hM, sub_zero, abs_of_nonneg (D_nonneg _ _), beta_small h1] at h4
      rw [D_ends_zero hM, sub_zero, abs_of_nonneg (D_nonneg _ _)]
      exact le_antisymm h3 h4
  · rintro _ ⟨p, q, hp, hq, h, rfl⟩
    exact (D_sub_le hM hp hq).trans (mul_le_mul_of_nonneg_left (beta_mono h) (CM_pos hM).le)

/-! ### Strictness for positive laws -/

/-- For strictly positive laws the mean of the common part is interior. -/
theorem commonMean_interior (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q)
    (hp' : ∀ j ≤ M, 0 < p j) (hq' : ∀ j ≤ M, 0 < q j) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    0 < commonMean M p q (Yn M u) ∧ commonMean M p q (Yn M u) < 1 := by
  obtain ⟨hY0, hY1⟩ := Yn_mem hM h0 h1
  have h3 : 1 - u ^ M ≠ 0 := (sub_pos.2 (pow_lt_one₀ h0.le h1 (by omega))).ne'
  have h4 : Yn M u 0 = 1 := by rw [Yn, pow_zero, div_self h3]
  have h5 : Yn M u M = 0 := by rw [Yn, sub_self, zero_div]
  have hm : ∀ j ∈ range (M + 1), 0 < min (p j) (q j) := fun j hj => by
    have hj' : j ≤ M := by have := mem_range.1 hj; omega
    exact lt_min (hp' j hj') (hq' j hj')
  have hc : 0 < common M p q := sum_pos hm (by simp)
  have hle : ∀ j ∈ range (M + 1), j ≤ M := fun j hj => by have := mem_range.1 hj; omega
  refine ⟨div_pos (sum_pos' (fun j hj => mul_nonneg (hm j hj).le (hY0 j (hle j hj)))
    ⟨0, by simp, ?_⟩) hc, (div_lt_one hc).2 (sum_lt_sum (fun j hj =>
      mul_le_of_le_one_right (hm j hj).le (hY1 j (hle j hj))) ⟨M, by simp, ?_⟩)⟩
  · rw [h4, mul_one]; exact hm 0 (by simp)
  · rw [h5, mul_zero]; exact hm M (by simp)

/-- **No pair of strictly positive laws attains the supremum** at a positive radius. -/
theorem D_sub_lt (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q) (hp' : ∀ j ≤ M, 0 < p j)
    (hq' : ∀ j ≤ M, 0 < q j) {ε : ℝ} (hε : 0 < ε) (h : TV M p q ≤ ε) :
    |D M p - D M q| < CM M * beta ε := by
  have key : ∀ p q : ℕ → ℝ, Law M p → Law M q → (∀ j ≤ M, 0 < p j) → (∀ j ≤ M, 0 < q j) →
      TV M p q ≤ ε → D M p - D M q < CM M * beta ε := by
    intro p q hp hq hp' hq' h
    have hnc : ∀ s : ℕ → ℝ, (∀ j ≤ M, 0 < s j) → Nonconst M s := fun s hs =>
      ⟨0, 1, by norm_num, hM, hs 0 (by omega), hs 1 hM⟩
    obtain ⟨u, h0, h1, hu⟩ := exists_max M p
    obtain ⟨h0, h1⟩ := max_interior hp (hnc p hp') h0 h1 hu
    obtain ⟨hY0, hY1⟩ := Yn_mem hM h0 h1
    have h4 := H_le_D (M := M) (p := q) h0.le h1.le
    have hc : 0 < (u * (1 - u ^ M)) ^ 2 := by
      have := sub_pos.2 (pow_lt_one₀ h0.le h1 (by omega : M ≠ 0)); positivity
    have hV : Vr M p (Yn M u) - Vr M q (Yn M u) < beta ε := by
      rcases (TV_nonneg M p q).eq_or_lt with h2 | h2
      · have h3 := eq_of_TV_zero h2.symm
        rw [Vr, Vr, E_congr h3, E_congr h3, sub_self]
        exact beta_pos hε
      rcases le_or_gt (TV M p q) (1 / 2) with h3 | h3
      · refine lt_of_lt_of_le ?_ (beta_mono h)
        rw [beta_small h3]
        refine (Vr_sub_le hp hq hY0 hY1 h2 h3).trans_lt ?_
        obtain ⟨h5, h6⟩ := commonMean_interior hM hp hq hp' hq' h0 h1
        have h7 := mul_pos h5 (sub_pos.2 h6)
        exact mul_lt_of_lt_one_right (mul_pos h2 (by linarith)) (by linarith)
      · rw [beta_large (by linarith)]
        have h5 := Vr_le_quarter hp hY0 hY1
        have h6 := H_pos hq (hnc q hq') h0 h1
        rw [H_eq_Vr hq hM h0 h1] at h6
        have h7 := (mul_pos_iff_of_pos_left hc).1 h6
        linarith
    have h5 : H M p u - H M q u < CM M * beta ε := by
      rw [H_eq_Vr hp hM h0 h1, H_eq_Vr hq hM h0 h1, ← mul_sub]
      exact (mul_lt_mul_of_pos_left hV hc).trans_le
        (mul_le_mul_of_nonneg_right (range_le hM h0.le h1.le) (beta_nonneg hε.le))
    linarith
  rw [abs_lt]
  have h1 := key p q hp hq hp' hq' h
  have h2 := key q p hq hp hq' hp' (by rwa [TV_comm])
  constructor <;> linarith

/-! ### Approximation inside the class -/

/-- Adding `n - k` steps at the first and `k` steps at the last index. -/
def zends (M n k j : ℕ) : ℕ := if j = 0 then n - k else if j = M then k else 0

theorem sum_zends (hM : 1 ≤ M) {n k : ℕ} (hk : k ≤ n) : ∑ j ∈ range (M + 1), zends M n k j = n := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ', sum_eq_zero fun j hj => by
    rw [zends, if_neg (by omega), if_neg (by have := mem_range.1 hj; omega)]]
  rw [zends, zends, if_pos rfl, if_neg (by omega), if_pos rfl]; omega

theorem sum_class (M : ℕ) (z : ℕ → ℕ) : ∑ j ∈ range (M + 1), (b M j + Lstep M * z j) =
    Sb M + Lstep M * ∑ j ∈ range (M + 1), z j := by
  rw [sum_add_distrib, ← mul_sum, Sb]

theorem Lstep_ge (M : ℕ) : 72 ≤ Lstep M := by
  unfold Lstep; have := le_max_left 8 (2 * T M); omega

/-- The distance of a class law to a mixture of the endpoints. -/
theorem TV_class_ends (hM : 3 ≤ M) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (hkt : |(k : ℝ) - n * t| ≤ 1) :
    TV M (pw (fun j => b M j + Lstep M * zends M n k j) M) (ends M t) ≤ (Sb M + Lstep M) / n := by
  have hM1 : 1 ≤ M := by omega
  have hsum : ∑ j ∈ range (M + 1), (b M j + Lstep M * zends M n k j) = Sb M + Lstep M * n := by
    rw [sum_class, sum_zends hM1 hk]
  set U : ℝ := (Sb M : ℝ) + Lstep M * n with hU
  have hL : (72 : ℝ) ≤ Lstep M := by exact_mod_cast Lstep_ge M
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hSb : (0 : ℝ) < Sb M := by exact_mod_cast Sb_pos hM
  have hUpos : 0 < U := by positivity
  have hUn : (n : ℝ) ≤ U := by nlinarith
  have hl := law_ends hM1 h0 h1
  have hj : ∀ j ∈ range (M + 1), |pw (fun j => b M j + Lstep M * zends M n k j) M j - ends M t j| ≤
      ((b M j : ℝ) + Sb M * ends M t j + Lstep M * |(zends M n k j : ℝ) - n * ends M t j|) / U := by
    intro j hj
    have h2 := hl.nonneg j (by have := mem_range.1 hj; omega)
    have h3 : pw (fun j => b M j + Lstep M * zends M n k j) M j - ends M t j =
        ((b M j : ℝ) - Sb M * ends M t j + Lstep M * ((zends M n k j : ℝ) - n * ends M t j)) / U := by
      rw [pw, hsum]; push_cast; rw [← hU]; field_simp; rw [hU]; ring
    rw [h3, abs_div, abs_of_pos hUpos]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hUpos.le
    · refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    · rw [abs_mul, abs_of_nonneg (by positivity)]
  have h4 := sum_le_sum hj
  have h5 : ∑ j ∈ range (M + 1), |(zends M n k j : ℝ) - n * ends M t j| = 2 * |(k : ℝ) - n * t| := by
    rw [two_sum hM1 fun j h0 h1 => by
      rw [ends_other h0 h1, zends, if_neg h0, if_neg h1]; simp, ends_zero, ends_last hM1, zends,
      zends, if_pos rfl, if_neg (by omega), if_pos rfl, Nat.cast_sub hk,
      show (n : ℝ) - k - n * (1 - t) = -(k - n * t) by ring, abs_neg]
    ring
  rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hl.sum, h5,
    ← Nat.cast_sum, ← Sb] at h4
  rw [TV, div_le_iff₀ (by norm_num)]
  refine h4.trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ hn' hUn
  nlinarith

/-- Two class laws with the same total weight. -/
theorem TV_class_pair (hM : 3 ≤ M) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    TV M (pw (fun j => b M j + Lstep M * zends M n k j) M)
      (pw (fun j => b M j + Lstep M * zends M n 0 j) M) ≤ k / n := by
  have hM1 : 1 ≤ M := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (0 : ℝ) < Lstep M := by exact_mod_cast (by have := Lstep_ge M; omega : 0 < Lstep M)
  have hSb : (0 : ℝ) < Sb M := by exact_mod_cast Sb_pos hM
  set U : ℝ := (Sb M : ℝ) + Lstep M * n with hU
  have hUpos : 0 < U := by positivity
  have hj : ∀ j, pw (fun j => b M j + Lstep M * zends M n k j) M j -
      pw (fun j => b M j + Lstep M * zends M n 0 j) M j =
      Lstep M * ((zends M n k j : ℝ) - zends M n 0 j) / U := by
    intro j
    rw [pw, pw, sum_class, sum_class, sum_zends hM1 hk, sum_zends hM1 (Nat.zero_le n)]
    push_cast; rw [← hU]; ring
  rw [TV, two_sum hM1 fun j h0 h1 => by
    rw [hj, zends, zends, if_neg h0, if_neg h1, if_neg h0, if_neg h1]; simp, hj, hj]
  simp only [zends, if_pos, if_neg (by omega : ¬ M = 0), Nat.sub_zero, Nat.cast_sub hk, Nat.cast_zero]
  rw [show (Lstep M : ℝ) * ((n : ℝ) - k - n) / U = -(Lstep M * k / U) by ring, abs_neg, sub_zero,
    abs_of_nonneg (by positivity), div_le_div_iff₀ (by norm_num) hn']
  have h3 : (Lstep M : ℝ) * k / U * n ≤ k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hUpos, hU]
    have : (0 : ℝ) ≤ k * Sb M := by positivity
    nlinarith
  linarith

/-- **Theorem 1.3 inside the class**: the same supremum. -/
theorem modulus_class (hM : 3 ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB {x | ∃ p q, InClass M p ∧ InClass M q ∧ TV M p q ≤ ε ∧ x = |D M p - D M q|}
      (CM M * beta ε) := by
  have hM1 : 1 ≤ M := by omega
  constructor
  · rintro _ ⟨p, q, hp, hq, h, rfl⟩
    exact (modulus_simplex hM1 hε).2 ⟨p, q, (hp.good hM).law, (hq.good hM).law, h, rfl⟩
  · intro c hc
    set t := min ε (1 / 2) with ht
    have h1 : t ≤ (1 / 2 : ℝ) := min_le_right _ _
    have h2 : 0 ≤ t := le_min hε (by norm_num)
    have hC := CM_pos hM1
    set K : ℝ := Sb M + Lstep M
    have hK : 0 ≤ K := by positivity
    have key : ∀ n : ℕ, 0 < n → CM M * beta ε ≤ c + 2 * CM M * K / n := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hnt : 0 ≤ n * t := by positivity
      set k := ⌊(n : ℝ) * t⌋₊
      have hk1 : (k : ℝ) ≤ n * t := Nat.floor_le hnt
      have hk2 : (n : ℝ) * t < k + 1 := Nat.lt_floor_add_one _
      have hkn : k ≤ n := by
        have : (k : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
      have hPc : InClass M (pw (fun j => b M j + Lstep M * zends M n k j) M) := ⟨_, rfl⟩
      have hQc : InClass M (pw (fun j => b M j + Lstep M * zends M n 0 j) M) := ⟨_, rfl⟩
      have hP := TV_class_ends hM hn hkn h2 (by linarith) (by rw [abs_le]; constructor <;> linarith)
      have hQ := TV_class_ends hM hn (Nat.zero_le n) le_rfl zero_le_one (by simp)
      have hPQ := (TV_class_pair hM hn hkn).trans
        ((div_le_iff₀ hn').2 (by linarith : (k : ℝ) ≤ t * n))
      have h3 := hc ⟨_, _, hPc, hQc, hPQ.trans (min_le_left _ _), rfl⟩
      have h4 := D_sub_le hM1 (hPc.good hM).law (law_ends hM1 h2 (by linarith))
      have h5 := D_sub_le hM1 (hQc.good hM).law (law_ends hM1 le_rfl zero_le_one)
      have h6 := D_ends_ge hM1 h2 (by linarith : t ≤ 1)
      have h7 := mul_le_mul_of_nonneg_left ((beta_le (TV_nonneg _ _ _)).trans hP) hC.le
      have h8 := mul_le_mul_of_nonneg_left ((beta_le (TV_nonneg _ _ _)).trans hQ) hC.le
      rw [D_ends_zero hM1] at h5
      have h9 := (abs_le.1 (h4.trans h7)).1
      have h10 := (abs_le.1 (h5.trans h8)).2
      have h11 := (le_abs_self _).trans h3
      have h12 : CM M * beta ε = CM M * (t * (1 - t)) := rfl
      have h13 : 2 * CM M * K / n = CM M * (K / n) + CM M * (K / n) := by ring
      rw [h12, h13]
      linarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * CM M * K / δ)
    have hn' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    refine (key n (by exact_mod_cast hn')).trans (add_le_add_right ?_ c)
    rw [div_le_iff₀ hn']
    rw [div_lt_iff₀ hδ] at hn
    linarith

/-- In the class no pair attains the supremum at a positive radius. -/
theorem modulus_class_strict (hM : 3 ≤ M) {ε : ℝ} (hε : 0 < ε) (hp : InClass M p) (hq : InClass M q)
    (h : TV M p q ≤ ε) : |D M p - D M q| < CM M * beta ε :=
  D_sub_lt (by omega) (hp.good hM).law (hq.good hM).law (hp.good hM).pos (hq.good hM).pos hε h

/-- A constant that works for all pairs is at least `C_M` once the supremum is known. -/
theorem lipschitz_aux (hM : 1 ≤ M) {𝒮 : (ℕ → ℝ) → Prop}
    (hS : ∀ ε : ℝ, 0 ≤ ε → IsLUB {x | ∃ p q, 𝒮 p ∧ 𝒮 q ∧ TV M p q ≤ ε ∧ x = |D M p - D M q|}
      (CM M * beta ε)) (h1 : ∀ p q, 𝒮 p → 𝒮 q → |D M p - D M q| ≤ CM M * TV M p q) :
    IsLeast {K : ℝ | ∀ p q, 𝒮 p → 𝒮 q → |D M p - D M q| ≤ K * TV M p q} (CM M) := by
  refine ⟨h1, fun K hK => ?_⟩
  have hC := CM_pos hM
  by_contra hcon
  have hK' : max K 0 < CM M := max_lt (not_le.1 hcon) hC
  set K' := max K 0
  have hK0 : 0 ≤ K' := le_max_right _ _
  set ε := min (1 / 2) ((CM M - K') / (2 * CM M)) with hε
  have h2 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have h3 : ε ≤ 1 / 2 := min_le_left _ _
  have h4 : ε * (2 * CM M) ≤ CM M - K' := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have h5 : CM M * beta ε ≤ K' * ε := by
    refine (hS ε h2.le).2 ?_
    rintro _ ⟨p, q, hp, hq, h, rfl⟩
    exact (hK p q hp hq).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
      (TV_nonneg M p q)).trans (mul_le_mul_of_nonneg_left h hK0))
  rw [beta_small h3, show CM M * (ε * (1 - ε)) = CM M * (1 - ε) * ε by ring] at h5
  have h6 := le_of_mul_le_mul_right h5 h2
  linarith

/-- **`C_M` is the optimal Lipschitz constant** on the closed simplex. -/
theorem lipschitz_simplex (hM : 1 ≤ M) :
    IsLeast {K : ℝ | ∀ p q, Law M p → Law M q → |D M p - D M q| ≤ K * TV M p q} (CM M) :=
  lipschitz_aux hM (fun _ hε => (modulus_simplex hM hε).isLUB) fun p q hp hq =>
    (D_sub_le hM hp hq).trans
      (mul_le_mul_of_nonneg_left (beta_le (TV_nonneg M p q)) (CM_pos hM).le)

/-- **`C_M` is the optimal Lipschitz constant** inside the class. -/
theorem lipschitz_class (hM : 3 ≤ M) :
    IsLeast {K : ℝ | ∀ p q, InClass M p → InClass M q → |D M p - D M q| ≤ K * TV M p q} (CM M) :=
  lipschitz_aux (by omega) (fun _ hε => modulus_class hM hε) fun p q hp hq =>
    (D_sub_le (by omega) (hp.good hM).law (hq.good hM).law).trans
      (mul_le_mul_of_nonneg_left (beta_le (TV_nonneg M p q)) (CM_pos (by omega)).le)

/-! ### Density -/

/-- Rounding down in units of `L`. -/
noncomputable def rounded (M n : ℕ) (θ : ℕ → ℝ) : ℕ → ℝ :=
  pw (fun j => b M j + Lstep M * ⌊(n : ℝ) * θ j⌋₊) M

theorem b_le_Lstep (hM : 3 ≤ M) {j : ℕ} (hj : j ≤ M) : 0 < b M j ∧ b M j ≤ Lstep M := by
  have h := (cong_class hM fun _ => 0).pos j hj
  simp only [mul_zero, add_zero] at h
  refine ⟨h, ?_⟩
  have h1 := Lstep_ge M
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [b_zero]; split_ifs <;> omega
  rcases Nat.lt_or_ge j M with h2 | h2
  · have := b_le_twelve h0 h2; omega
  · rw [show j = M by omega, b_last (by omega), Lstep]
    have := le_max_right 8 (2 * T M); omega

/-- **Proposition 7.2.** -/
theorem density (hM : 3 ≤ M) {θ : ℕ → ℝ} (hθ : Law M θ) {n : ℕ} (hn : 0 < n) :
    InClass M (rounded M n θ) ∧
    ∑ j ∈ range (M + 1), (b M j + Lstep M * ⌊(n : ℝ) * θ j⌋₊) ≤ Sb M + n * Lstep M ∧
    TV M (rounded M n θ) θ ≤ M / n ∧
    |D M (rounded M n θ) - D M θ| ≤ CM M * beta (M / n) := by
  have hM1 : 1 ≤ M := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (0 : ℝ) < Lstep M := by exact_mod_cast (by have := Lstep_ge M; omega : 0 < Lstep M)
  have hin : InClass M (rounded M n θ) := ⟨_, rfl⟩
  have hlaw := (hin.good hM).law
  have hle : ∀ j ∈ range (M + 1), j ≤ M := fun j hj => by have := mem_range.1 hj; omega
  have hfl : ∀ j ∈ range (M + 1), ((⌊(n : ℝ) * θ j⌋₊ : ℕ) : ℝ) ≤ n * θ j := fun j hj =>
    Nat.floor_le (mul_nonneg hn'.le (hθ.nonneg j (hle j hj)))
  have hsumfl : ∑ j ∈ range (M + 1), ⌊(n : ℝ) * θ j⌋₊ ≤ n := by
    have := sum_le_sum hfl
    rw [← mul_sum, hθ.sum, mul_one, ← Nat.cast_sum] at this
    exact_mod_cast this
  have hTV : TV M (rounded M n θ) θ ≤ M / n := by
    set p := rounded M n θ with hp
    set η : ℕ → ℝ := fun j => (b M j : ℝ) / Lstep M + (⌊(n : ℝ) * θ j⌋₊ : ℕ) - n * θ j with hη
    have hη1 : ∀ j ∈ range (M + 1), |η j| ≤ 1 := by
      intro j hj
      obtain ⟨h1, h2⟩ := b_le_Lstep hM (hle j hj)
      have h3 : (b M j : ℝ) / Lstep M ≤ 1 := (div_le_one hL).2 (by exact_mod_cast h2)
      have h4 : 0 < (b M j : ℝ) / Lstep M := div_pos (by exact_mod_cast h1) hL
      have h5 := hfl j hj
      have h6 := Nat.lt_floor_add_one ((n : ℝ) * θ j)
      rw [abs_le]; constructor <;> simp only [hη] <;> linarith
    set S : ℕ := ∑ j ∈ range (M + 1), (b M j + Lstep M * ⌊(n : ℝ) * θ j⌋₊) with hS
    have hSη : (S : ℝ) / Lstep M = n + ∑ j ∈ range (M + 1), η j := by
      simp only [hη]
      rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum, hθ.sum, hS, sum_class, Sb]
      push_cast; field_simp; ring
    have hS0 : (S : ℝ) ≠ 0 := by
      have h1 := Sb_pos hM
      have h2 : Sb M ≤ S := by rw [hS, sum_class]; omega
      exact_mod_cast (by omega : S ≠ 0)
    have hid : ∀ j, (n : ℝ) * (p j - θ j) = η j - (∑ i ∈ range (M + 1), η i) * p j := by
      intro j
      have h1 : p j = ((b M j : ℝ) + Lstep M * (⌊(n : ℝ) * θ j⌋₊ : ℕ)) / S := by
        rw [hp, rounded, pw, ← hS]; push_cast; rfl
      have h2 : ((S : ℝ) / Lstep M) * p j = (b M j : ℝ) / Lstep M + (⌊(n : ℝ) * θ j⌋₊ : ℕ) := by
        rw [h1]; field_simp
      rw [hSη] at h2
      simp only [hη] at h2 ⊢
      linarith
    set A := (range (M + 1)).filter fun j => θ j < p j with hA
    set A' := (range (M + 1)).filter fun j => ¬ θ j < p j with hA'
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ A, f j + ∑ j ∈ A', f j = ∑ j ∈ range (M + 1), f j :=
      fun f => sum_filter_add_sum_filter_not _ _ _
    have hAs : A ⊆ range (M + 1) := filter_subset _ _
    have hAs' : A' ⊆ range (M + 1) := filter_subset _ _
    have hdiff : ∑ j ∈ range (M + 1), (p j - θ j) = 0 := by
      rw [sum_sub_distrib, hlaw.sum, hθ.sum, sub_self]
    have hTVA : TV M p θ = ∑ j ∈ A, (p j - θ j) := by
      have h1 := hsplit fun j => |p j - θ j|
      have h2 := hsplit fun j => p j - θ j
      rw [sum_congr rfl fun j hj => abs_of_pos (sub_pos.2 (mem_filter.1 hj).2),
        sum_congr rfl fun j (hj : j ∈ A') => abs_of_nonpos
          (sub_nonpos.2 (not_lt.1 (mem_filter.1 hj).2)), sum_neg_distrib] at h1
      rw [hdiff] at h2
      rw [TV, ← h1]; linarith
    rcases A.eq_empty_or_nonempty with h0 | h0
    · rw [hTVA, h0, sum_empty]; positivity
    have h0' : A'.Nonempty := by
      by_contra h1
      rw [not_nonempty_iff_eq_empty] at h1
      have h2 := hsplit fun j => p j - θ j
      rw [h1, sum_empty, add_zero, hdiff] at h2
      have h3 : 0 < ∑ j ∈ A, (p j - θ j) :=
        sum_pos (fun j hj => sub_pos.2 (mem_filter.1 hj).2) h0
      exact h3.ne' h2
    have hcard : A.card + A'.card = M + 1 := by
      rw [hA, hA', card_filter_add_card_filter_not, card_range]
    have hηA : ∀ B ⊆ range (M + 1), |∑ j ∈ B, η j| ≤ B.card := fun B hB =>
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => hη1 j (hB hj)).trans (by simp))
    have h1 := (abs_le.1 (hηA A hAs)).2
    have h2 := (abs_le.1 (hηA A' hAs')).1
    have h3 : (A.card : ℝ) ≤ M := by
      have := h0'.card_pos; exact_mod_cast (by omega : A.card ≤ M)
    have h4 : (A'.card : ℝ) ≤ M := by
      have := h0.card_pos; exact_mod_cast (by omega : A'.card ≤ M)
    have hpA0 : 0 ≤ ∑ j ∈ A, p j := sum_nonneg fun j hj => hlaw.nonneg j (hle j (hAs hj))
    have hpA1 : ∑ j ∈ A, p j ≤ 1 := by
      have h5 := hsplit p
      rw [hlaw.sum] at h5
      have : 0 ≤ ∑ j ∈ A', p j := sum_nonneg fun j hj => hlaw.nonneg j (hle j (hAs' hj))
      linarith
    have h5 : (n : ℝ) * TV M p θ = (1 - ∑ j ∈ A, p j) * ∑ j ∈ A, η j -
        (∑ j ∈ A, p j) * ∑ j ∈ A', η j := by
      rw [hTVA, mul_sum, sum_congr rfl fun j _ => hid j, sum_sub_distrib, ← mul_sum, ← hsplit η]
      ring
    rw [le_div_iff₀ hn', mul_comm, h5]
    have h6 := mul_le_mul_of_nonneg_left (h1.trans h3) (sub_nonneg.2 hpA1)
    have h7 := mul_le_mul_of_nonneg_left (by linarith : -∑ j ∈ A', η j ≤ (M : ℝ)) hpA0
    linarith
  refine ⟨hin, ?_, hTV, (D_sub_le hM1 hlaw hθ).trans
    (mul_le_mul_of_nonneg_left (beta_mono hTV) (CM_pos hM1).le)⟩
  rw [sum_class, mul_comm n]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsumfl) _

/-- **Density** of the class in the simplex. -/
theorem class_dense (hM : 3 ≤ M) {θ : ℕ → ℝ} (hθ : Law M θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p, InClass M p ∧ TV M p θ < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) / δ)
  have hn' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨h1, -, h2, -⟩ := density hM hθ (by exact_mod_cast hn' : 0 < n)
  refine ⟨_, h1, h2.trans_lt ?_⟩
  rw [div_lt_iff₀ hn']; rwa [div_lt_iff₀ hδ, mul_comm] at hn

/-- **Corollary 7.3.** Arbitrarily small positive values inside the class, with arbitrarily large
reduced denominators. The remaining assertions hold for every law of the class. -/
theorem small_values (hM : 3 ≤ M) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∃ p, InClass M p ∧ 0 < D M p ∧ D M p < δ ∧ K < denom M p := by
  have hM1 : 1 ≤ M := by omega
  have hC := CM_pos hM1
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  obtain ⟨p, hp, hTV⟩ := class_dense hM (law_ends hM1 le_rfl zero_le_one (t := 0))
    (lt_min (div_pos hδ hC) (div_pos one_pos (by positivity : (0 : ℝ) < 2 * (K + 1))))
  have hg := hp.good hM
  have h1 := D_sub_le hM1 hg.law (law_ends hM1 le_rfl zero_le_one (t := 0))
  rw [D_ends_zero hM1, sub_zero, abs_of_nonneg (D_nonneg _ _)] at h1
  refine ⟨p, hp, D_pos hg.law ⟨0, 1, by norm_num, hM1, hg.pos 0 (by omega), hg.pos 1 hM1⟩, ?_, ?_⟩
  · refine h1.trans_lt ((mul_le_mul_of_nonneg_left (beta_le (TV_nonneg _ _ _)) hC.le).trans_lt ?_)
    have h2 := (lt_div_iff₀ hC).1 (hTV.trans_le (min_le_left _ _))
    linarith
  · have h2 := hTV.trans_le (min_le_right _ _)
    have h3 : p 1 ≤ 2 * TV M p (ends M 0) := by
      have h4 := single_le_sum (f := fun j => |p j - ends M 0 j|) (fun j _ => abs_nonneg _)
        (mem_range.2 (by omega : 1 < M + 1))
      rw [ends_other one_ne_zero (by omega), sub_zero, abs_of_pos (hg.pos 1 hM1)] at h4
      rw [TV]; linarith
    have h5 := denom_mul_ge_one hg.pos hg.rational (by omega : 1 ≤ M)
    have h6 : p 1 < 1 / (K + 1) := by
      refine h3.trans_lt ?_
      rw [lt_div_iff₀ (by positivity)] at h2 ⊢; linarith
    rw [lt_div_iff₀ hKpos] at h6
    by_contra h7
    have h8 : (denom M p : ℝ) ≤ K := by exact_mod_cast not_lt.1 h7
    have h9 := hg.pos 1 hM1
    nlinarith

end CF.P33
