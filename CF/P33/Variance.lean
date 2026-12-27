module

public import CF.P33.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity


@[expose] public section

/-! # P33 · Lemma 7.1: variances of two laws, and the upper bound for the modulus -/

namespace CF.P33

open Finset

variable {M : ℕ} {p q : ℕ → ℝ}

/-- The variance of `Y` under `p`. -/
def Vr (M : ℕ) (p Y : ℕ → ℝ) : ℝ := E M p (fun j => Y j ^ 2) - E M p Y ^ 2

/-- Total variation distance. -/
noncomputable def TV (M : ℕ) (p q : ℕ → ℝ) : ℝ := (∑ j ∈ range (M + 1), |p j - q j|) / 2

/-- The function `t (1 - t)`, `t = min ε (1/2)`. -/
noncomputable def beta (ε : ℝ) : ℝ := min ε (1 / 2) * (1 - min ε (1 / 2))

/-- The common mass of two laws. -/
noncomputable def common (M : ℕ) (p q : ℕ → ℝ) : ℝ := ∑ j ∈ range (M + 1), min (p j) (q j)

/-- The mean of `Y` under the normalized common part. -/
noncomputable def commonMean (M : ℕ) (p q Y : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (M + 1), min (p j) (q j) * Y j) / common M p q

theorem TV_comm (M : ℕ) (p q : ℕ → ℝ) : TV M p q = TV M q p := by
  simp only [TV, abs_sub_comm]

theorem TV_nonneg (M : ℕ) (p q : ℕ → ℝ) : 0 ≤ TV M p q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem beta_mono {x y : ℝ} (h : x ≤ y) : beta x ≤ beta y := by
  unfold beta
  have h1 : min x (1 / 2) ≤ min y (1 / 2) := min_le_min_right _ h
  have h2 : min y (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  nlinarith

theorem beta_le {x : ℝ} (h : 0 ≤ x) : beta x ≤ x := by
  unfold beta
  have h1 : min x (1 / 2) ≤ x := min_le_left _ _
  have h2 : 0 ≤ min x (1 / 2) := le_min h (by norm_num)
  nlinarith

theorem beta_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ beta x := by
  unfold beta
  have h1 : min x (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  have h2 : 0 ≤ min x (1 / 2) := le_min h (by norm_num)
  nlinarith

theorem beta_pos {x : ℝ} (h : 0 < x) : 0 < beta x := by
  unfold beta
  have h1 : min x (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
  have h2 : 0 < min x (1 / 2) := lt_min h (by norm_num)
  nlinarith

theorem beta_small {x : ℝ} (h : x ≤ 1 / 2) : beta x = x * (1 - x) := by
  rw [beta, min_eq_left h]

theorem beta_large {x : ℝ} (h : 1 / 2 ≤ x) : beta x = 1 / 4 := by
  rw [beta, min_eq_right h]; norm_num

theorem common_eq (hp : Law M p) (hq : Law M q) : common M p q = 1 - TV M p q := by
  have h : ∀ j, min (p j) (q j) = (p j + q j - |p j - q j|) / 2 := fun j => by
    rcases le_total (p j) (q j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [common, TV, sum_congr rfl fun j _ => h j, ← sum_div, sum_sub_distrib, sum_add_distrib, hp.sum,
    hq.sum]
  ring

theorem common_comm (M : ℕ) (p q : ℕ → ℝ) : common M p q = common M q p := by
  simp only [common, min_comm]

theorem commonMean_comm (M : ℕ) (p q Y : ℕ → ℝ) : commonMean M p q Y = commonMean M q p Y := by
  simp only [commonMean, common_comm M p q, min_comm]

theorem Vr_nonneg (hp : Law M p) (Y : ℕ → ℝ) : 0 ≤ Vr M p Y := by
  have h := pair_formula₂ p Y Y (M + 1)
  rw [hp.sum, one_mul] at h
  have h1 : Vr M p Y = ∑ j ∈ range (M + 1), ∑ i ∈ range j, p i * p j * ((Y i - Y j) * (Y i - Y j)) := by
    rw [h, Vr, E, E]; simp only [pow_two]
  rw [h1]
  exact pair_sum_nonneg fun i j hij hj => mul_nonneg
    (mul_nonneg (hp.nonneg i (by omega)) (hp.nonneg j (by omega))) (mul_self_nonneg _)

theorem Vr_le_quarter (hp : Law M p) {Y : ℕ → ℝ} (h0 : ∀ j ≤ M, 0 ≤ Y j) (h1 : ∀ j ≤ M, Y j ≤ 1) :
    Vr M p Y ≤ 1 / 4 := by
  have h : E M p (fun j => Y j ^ 2) ≤ E M p Y := sum_le_sum fun j hj => by
    have hj' : j ≤ M := by have := mem_range.1 hj; omega
    exact mul_le_mul_of_nonneg_left (by nlinarith [h0 j hj', h1 j hj']) (hp.nonneg j hj')
  unfold Vr
  nlinarith [sq_nonneg (E M p Y - 1 / 2)]

/-- The scalar inequality behind the lemma. -/
theorem phi_bound {τ r a m a' m' : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (ham : a ≤ m) (hm : m ^ 2 ≤ a)
    (ha' : m' ^ 2 ≤ a') :
    (τ * a - ((1 - τ) * r + τ * m) ^ 2) - (τ * a' - ((1 - τ) * r + τ * m') ^ 2) ≤
      τ * (1 - τ) * (1 - 2 * r * (1 - r)) := by
  have h1 : 0 ≤ a' - m' ^ 2 + (1 - τ) * (m' - r) ^ 2 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) (sq_nonneg (m' - r)); linarith
  have h2 : a - m ^ 2 + (1 - τ) * (m - r) ^ 2 ≤ (1 - τ) * (1 - 2 * r * (1 - r)) := by
    have h3 : 0 ≤ (1 - 2 * τ) * (m - m ^ 2) := mul_nonneg (by linarith) (by linarith)
    have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) (sq_nonneg (1 - m - r))
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left (sub_le_sub h2 h1) hτ.le
  nlinarith

/-- The two moments of the remaining part of a law. -/
theorem rest_moments {c : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hc : ∀ j ≤ M, 0 ≤ c j)
    (hs : ∑ j ∈ range (M + 1), c j = τ) {Y : ℕ → ℝ} (h0 : ∀ j ≤ M, 0 ≤ Y j) (h1 : ∀ j ≤ M, Y j ≤ 1) :
    (∑ j ∈ range (M + 1), c j * Y j ^ 2) / τ ≤ (∑ j ∈ range (M + 1), c j * Y j) / τ ∧
      ((∑ j ∈ range (M + 1), c j * Y j) / τ) ^ 2 ≤ (∑ j ∈ range (M + 1), c j * Y j ^ 2) / τ := by
  constructor
  · refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) hτ.le
    have hj' : j ≤ M := by have := mem_range.1 hj; omega
    exact mul_le_mul_of_nonneg_left (by nlinarith [h0 j hj', h1 j hj']) (hc j hj')
  · have h := pair_formula₂ c Y Y (M + 1)
    have h2 : 0 ≤ ∑ j ∈ range (M + 1), ∑ i ∈ range j, c i * c j * ((Y i - Y j) * (Y i - Y j)) :=
      pair_sum_nonneg fun i j hij hj => mul_nonneg
        (mul_nonneg (hc i (by omega)) (hc j (by omega))) (mul_self_nonneg _)
    rw [h, hs] at h2
    simp only [← pow_two] at h2
    rw [div_pow, div_le_div_iff₀ (by positivity) hτ]
    nlinarith

theorem Vr_sub_le (hp : Law M p) (hq : Law M q) {Y : ℕ → ℝ} (h0 : ∀ j ≤ M, 0 ≤ Y j)
    (h1 : ∀ j ≤ M, Y j ≤ 1) (hτ : 0 < TV M p q) (hτ2 : TV M p q ≤ 1 / 2) :
    Vr M p Y - Vr M q Y ≤ TV M p q * (1 - TV M p q) *
      (1 - 2 * commonMean M p q Y * (1 - commonMean M p q Y)) := by
  set τ := TV M p q
  have hcm := common_eq hp hq
  have hl : common M p q ≠ 0 := by rw [hcm]; linarith
  have key : ∀ s : ℕ → ℝ, Law M s → (∀ j, min (p j) (q j) ≤ s j) →
      ∃ a m : ℝ, a ≤ m ∧ m ^ 2 ≤ a ∧
        Vr M s Y = (∑ j ∈ range (M + 1), min (p j) (q j) * Y j ^ 2) + τ * a -
          ((1 - τ) * commonMean M p q Y + τ * m) ^ 2 := by
    intro s hs hmin
    have hsum : ∑ j ∈ range (M + 1), (s j - min (p j) (q j)) = τ := by
      rw [sum_sub_distrib, hs.sum, ← common, hcm]; ring
    obtain ⟨h2, h3⟩ := rest_moments hτ (fun j _ => sub_nonneg.2 (hmin j)) hsum h0 h1
    refine ⟨_, _, h2, h3, ?_⟩
    rw [← hcm, commonMean, mul_div_cancel₀ _ hl, mul_div_cancel₀ _ hτ.ne', mul_div_cancel₀ _ hτ.ne',
      ← sum_add_distrib, ← sum_add_distrib, Vr, E, E]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · congr 1; exact sum_congr rfl fun j _ => by ring
  obtain ⟨a, m, h2, h3, h4⟩ := key p hp fun j => min_le_left _ _
  obtain ⟨a', m', h5, h6, h7⟩ := key q hq fun j => min_le_right _ _
  have h8 := phi_bound (r := commonMean M p q Y) hτ hτ2 h2 h3 h6
  rw [h4, h7]; linarith

theorem eq_of_TV_zero (h : TV M p q = 0) : ∀ j ≤ M, p j = q j := by
  intro j hj
  have h1 : ∑ j ∈ range (M + 1), |p j - q j| = 0 := by unfold TV at h; linarith
  have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h1 j (mem_range.2 (by omega))
  exact sub_eq_zero.1 (abs_eq_zero.1 h2)

theorem E_congr (h : ∀ j ≤ M, p j = q j) (f : ℕ → ℝ) : E M p f = E M q f :=
  sum_congr rfl fun j hj => by rw [h j (by have := mem_range.1 hj; omega)]

/-- **Lemma 7.1**, the refined bound. -/
theorem variance_refined (hp : Law M p) (hq : Law M q) {Y : ℕ → ℝ} (h0 : ∀ j ≤ M, 0 ≤ Y j)
    (h1 : ∀ j ≤ M, Y j ≤ 1) (hτ : 0 < TV M p q) (hτ2 : TV M p q ≤ 1 / 2) :
    |Vr M p Y - Vr M q Y| ≤ TV M p q * (1 - TV M p q) *
      (1 - 2 * commonMean M p q Y * (1 - commonMean M p q Y)) := by
  rw [abs_le]
  refine ⟨?_, Vr_sub_le hp hq h0 h1 hτ hτ2⟩
  have h := Vr_sub_le hq hp h0 h1 (by rwa [TV_comm]) (by rwa [TV_comm])
  rw [TV_comm M q p, commonMean_comm M q p] at h
  linarith

theorem commonMean_mem (hp : Law M p) (hq : Law M q) {Y : ℕ → ℝ} (h0 : ∀ j ≤ M, 0 ≤ Y j)
    (h1 : ∀ j ≤ M, Y j ≤ 1) : 0 ≤ commonMean M p q Y ∧ commonMean M p q Y ≤ 1 := by
  have hm : ∀ j ∈ range (M + 1), 0 ≤ min (p j) (q j) := fun j hj => by
    have hj' : j ≤ M := by have := mem_range.1 hj; omega
    exact le_min (hp.nonneg j hj') (hq.nonneg j hj')
  have hc : 0 ≤ common M p q := sum_nonneg hm
  refine ⟨div_nonneg (sum_nonneg fun j hj => mul_nonneg (hm j hj)
    (h0 j (by have := mem_range.1 hj; omega))) hc, div_le_one_of_le₀ (sum_le_sum fun j hj => ?_) hc⟩
  exact mul_le_of_le_one_right (hm j hj) (h1 j (by have := mem_range.1 hj; omega))

/-- **Lemma 7.1.** -/
theorem variance_bound (hp : Law M p) (hq : Law M q) {Y : ℕ → ℝ} (h0 : ∀ j ≤ M, 0 ≤ Y j)
    (h1 : ∀ j ≤ M, Y j ≤ 1) : |Vr M p Y - Vr M q Y| ≤ beta (TV M p q) := by
  rcases (TV_nonneg M p q).eq_or_lt with h2 | h2
  · have h3 := eq_of_TV_zero h2.symm
    rw [Vr, Vr, E_congr h3, E_congr h3, sub_self, abs_zero]
    exact beta_nonneg h2.le
  rcases le_total (TV M p q) (1 / 2) with h3 | h3
  · refine (variance_refined hp hq h0 h1 h2 h3).trans ?_
    obtain ⟨h4, h5⟩ := commonMean_mem hp hq h0 h1
    rw [beta_small h3]
    refine mul_le_of_le_one_right (mul_nonneg h2.le (by linarith)) ?_
    have := mul_nonneg h4 (sub_nonneg.2 h5)
    linarith
  · rw [beta_large h3, abs_le]
    have := Vr_nonneg hp Y
    have := Vr_nonneg hq Y
    have := Vr_le_quarter hp h0 h1
    have := Vr_le_quarter hq h0 h1
    constructor <;> linarith

/-! ### The normalized powers -/

/-- The powers normalized to the unit interval. -/
noncomputable def Yn (M : ℕ) (u : ℝ) (j : ℕ) : ℝ := (u ^ j - u ^ M) / (1 - u ^ M)

/-- The point of the maximal range. -/
noncomputable def u0 (M : ℕ) : ℝ := ((M : ℝ) + 1) ^ (-(1 / (M : ℝ)))

/-- The constant `C_M`. -/
noncomputable def CM (M : ℕ) : ℝ := (M : ℝ) ^ 2 / ((M : ℝ) + 1) ^ (2 + 2 / (M : ℝ))

theorem Yn_mem {u : ℝ} (hM : 1 ≤ M) (h0 : 0 < u) (h1 : u < 1) :
    (∀ j ≤ M, 0 ≤ Yn M u j) ∧ ∀ j ≤ M, Yn M u j ≤ 1 := by
  have h2 : 0 < 1 - u ^ M := sub_pos.2 (pow_lt_one₀ h0.le h1 (by omega))
  refine ⟨fun j hj => div_nonneg (sub_nonneg.2 (pow_le_pow_of_le_one h0.le h1.le hj)) h2.le,
    fun j _ => (div_le_one h2).2 ?_⟩
  have := pow_le_one₀ (n := j) h0.le h1.le
  linarith

/-- The profile as a scaled variance. -/
theorem H_eq_Vr (hp : Law M p) (hM : 1 ≤ M) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    H M p u = (u * (1 - u ^ M)) ^ 2 * Vr M p (Yn M u) := by
  have h2 : 1 - u ^ M ≠ 0 := (sub_pos.2 (pow_lt_one₀ h0.le h1 (by omega))).ne'
  have hj : ∀ j, u ^ j = (1 - u ^ M) * Yn M u j + u ^ M := fun j => by
    rw [Yn]; field_simp; ring
  have hc : ∀ c : ℝ, ∑ j ∈ range (M + 1), p j * c = c := fun c => by
    rw [← sum_mul, hp.sum, one_mul]
  have e1 : Fp M p u = (1 - u ^ M) * E M p (Yn M u) + u ^ M := by
    rw [Fp, E, E, mul_sum]
    refine Eq.trans ?_ (congrArg (_ + ·) (hc (u ^ M)))
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [hj j]; ring
  have e2 : Fp M p (u ^ 2) = (1 - u ^ M) ^ 2 * E M p (fun j => Yn M u j ^ 2) +
      2 * (1 - u ^ M) * u ^ M * E M p (Yn M u) + (u ^ M) ^ 2 := by
    rw [Fp, E, E, E, mul_sum, mul_sum]
    refine Eq.trans ?_ (congrArg (_ + ·) (hc ((u ^ M) ^ 2)))
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← pow_mul, mul_comm 2 j, pow_mul, hj j]; ring
  rw [H, e1, e2, Vr]; ring

theorem u0_pos (M : ℕ) : 0 < u0 M := Real.rpow_pos_of_pos (by positivity) _

theorem u0_pow (hM : 1 ≤ M) : u0 M ^ M = 1 / ((M : ℝ) + 1) := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [u0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show -(1 / (M : ℝ)) * M = -1 by field_simp, Real.rpow_neg_one, one_div]

theorem u0_lt_one (hM : 1 ≤ M) : u0 M < 1 := by
  have h := u0_pow hM
  by_contra hcon
  have h1 := one_le_pow₀ (n := M) (not_lt.1 hcon)
  rw [h] at h1
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

theorem CM_eq (hM : 1 ≤ M) : CM M = (u0 M * (1 - u0 M ^ M)) ^ 2 := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [u0_pow hM, CM, Real.rpow_add hpos, u0,
    show (1 : ℝ) - 1 / ((M : ℝ) + 1) = M / (M + 1) by field_simp; ring, mul_pow,
    ← Real.rpow_natCast (((M : ℝ) + 1) ^ (-(1 / (M : ℝ)))) 2, ← Real.rpow_mul hpos.le,
    show -(1 / (M : ℝ)) * ((2 : ℕ) : ℝ) = -(2 / (M : ℝ)) by push_cast; ring, Real.rpow_neg hpos.le,
    Real.rpow_ofNat]
  field_simp

theorem CM_pos (hM : 1 ≤ M) : 0 < CM M := by
  rw [CM]
  have : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

/-- The maximal range of the powers, by Bernoulli's inequality. -/
theorem range_le (hM : 1 ≤ M) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : (u * (1 - u ^ M)) ^ 2 ≤ CM M := by
  rw [CM_eq hM]
  have h2 : 0 ≤ u * (1 - u ^ M) := mul_nonneg h0 (sub_nonneg.2 (pow_le_one₀ h0 h1))
  refine pow_le_pow_left₀ h2 ?_ 2
  have hu := u0_pos M
  set s := u / u0 M with hs
  have hs0 : 0 ≤ s := div_nonneg h0 hu.le
  have hus : u = u0 M * s := by rw [hs]; field_simp
  have hb := one_add_mul_le_pow (a := s - 1) (by linarith) (M + 1)
  rw [show 1 + (s - 1) = s by ring] at hb
  push_cast at hb
  rw [hus, mul_pow, u0_pow hM, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hu.le
  have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [pow_succ] at hb
  have e1 : s * (1 - 1 / ((M : ℝ) + 1) * s ^ M) = (((M : ℝ) + 1) * s - s ^ M * s) / (M + 1) := by
    field_simp
  have e2 : (1 : ℝ) - 1 / ((M : ℝ) + 1) = M / (M + 1) := by field_simp; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- **The upper bound for the modulus** on the complete simplex. -/
theorem D_sub_le (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q) :
    |D M p - D M q| ≤ CM M * beta (TV M p q) := by
  have key : ∀ p q : ℕ → ℝ, Law M p → Law M q → D M p - D M q ≤ CM M * beta (TV M p q) := by
    intro p q hp hq
    have hC := CM_pos hM
    rw [sub_le_iff_le_add]
    refine D_le fun u h0 h1 => ?_
    have hnn : 0 ≤ CM M * beta (TV M p q) + D M q :=
      add_nonneg (mul_nonneg hC.le (beta_nonneg (TV_nonneg M p q))) (D_nonneg M q)
    rcases h0.eq_or_lt with rfl | h0
    · rwa [H_zero]
    rcases h1.eq_or_lt with rfl | h1
    · rwa [H_one hp]
    obtain ⟨hY0, hY1⟩ := Yn_mem hM h0 h1
    have h2 := (abs_le.1 (variance_bound hp hq hY0 hY1)).2
    have h3 := range_le hM h0.le h1.le
    have h4 := H_le_D (M := M) (p := q) h0.le h1.le
    have h5 : H M p u - H M q u ≤ CM M * beta (TV M p q) := by
      rw [H_eq_Vr hp hM h0 h1, H_eq_Vr hq hM h0 h1, ← mul_sub]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h3 (beta_nonneg (TV_nonneg M p q)))
    linarith
  rw [abs_le]
  have h1 := key p q hp hq
  have h2 := key q p hq hp
  rw [TV_comm M q p] at h2
  constructor <;> linarith

end CF.P33
