import CF.P33.R10Checks

namespace CF.P33.R11
open Finset
variable {M : ℕ} {p q Y : ℕ → ℝ}

/-- The first moment of the common part bounds the full first moment
from below, with the remaining mass as the entire possible error. -/
private theorem common_moment_window (hp : Law M p) (hq : Law M q)
    (h0 : ∀ j ≤ M, 0 ≤ Y j) (h1 : ∀ j ≤ M, Y j ≤ 1) (hs : TV M p q < 1 / 2) :
    0 ≤ E M p Y - (1 - TV M p q) * commonMean M p q Y ∧
    E M p Y - (1 - TV M p q) * commonMean M p q Y ≤ TV M p q := by
  have hc : common M p q ≠ 0 := by rw [common_eq hp hq]; linarith
  rw [← common_eq hp hq, commonMean, mul_div_cancel₀ _ hc, E, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun j hj => ?_
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (h0 j (Nat.le_of_lt_succ (mem_range.mp hj)))
  · have hsum : ∑ j ∈ range (M + 1), (p j - min (p j) (q j)) = TV M p q := by
      rw [sum_sub_distrib, hp.sum, ← common, common_eq hp hq]
      ring
    refine le_trans (sum_le_sum fun j hj => ?_) hsum.le
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (min_le_left _ _))
      (h1 j (Nat.le_of_lt_succ (mem_range.mp hj)))

/-- At small positive total variation, equality of the oriented variance
difference forces a degenerate lower variance and saturates the Bernoulli
bound on the higher one. -/
theorem small_moments (hp : Law M p) (hq : Law M q) (h0 : ∀ j ≤ M, 0 ≤ Y j)
    (h1 : ∀ j ≤ M, Y j ≤ 1) (ht : 0 < TV M p q) (hs : TV M p q < 1 / 2)
    (he : Vr M p Y - Vr M q Y = beta (TV M p q)) :
    Vr M q Y = 0 ∧ Vr M p Y = E M p Y * (1 - E M p Y) ∧
    (E M p Y = TV M p q ∨ E M p Y = 1 - TV M p q) := by
  have hr := variance_refined hp hq h0 h1 ht hs.le
  rw [he, abs_of_pos (beta_pos ht), ← beta_small hs.le] at hr
  have hfac := le_of_mul_le_mul_left ((mul_one _).le.trans hr) (beta_pos ht)
  obtain ⟨hr0,hr1⟩ := commonMean_mem hp hq h0 h1
  have hend : commonMean M p q Y * (1 - commonMean M p q Y) = 0 :=
    le_antisymm (by linarith only [hfac]) (mul_nonneg hr0 (sub_nonneg.mpr hr1))
  have h2 : E M p (fun j => Y j ^ 2) ≤ E M p Y := sum_le_sum fun j hj => by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h0 j hj', h1 j hj']) (hp.nonneg j hj')
  have hv : Vr M p Y ≤ E M p Y * (1 - E M p Y) := by
    unfold Vr
    linarith only [h2]
  rw [beta_small hs.le] at he
  have hq0 := Vr_nonneg hq Y
  have hm : TV M p q * (1 - TV M p q) ≤ E M p Y * (1 - E M p Y) := by
    linarith only [he, hv, hq0]
  obtain ⟨hl,hu⟩ := common_moment_window hp hq h0 h1 hs
  have hmean : E M p Y = TV M p q ∨ E M p Y = 1 - TV M p q := by
    rcases mul_eq_zero.mp hend with hz | hz
    · rw [hz, mul_zero, sub_zero] at hu
      left
      apply hu.eq_of_not_lt
      intro hlt
      have := mul_pos (sub_pos.mpr hlt) (show 0 < 1 - TV M p q - E M p Y by linarith only [hs, hu])
      linarith only [this, hm]
    · rw [sub_eq_zero.mp hz |>.symm, mul_one] at hl
      right
      symm
      apply (sub_nonneg.mp hl).eq_of_not_lt
      intro hlt
      have := mul_pos (sub_pos.mpr hlt) (show 0 < E M p Y - TV M p q by linarith only [hs, hl])
      linarith only [this, hm]
  have hprod : E M p Y * (1 - E M p Y) = TV M p q * (1 - TV M p q) := by
    rcases hmean with h | h
    · rw [h]
    · rw [h]; ring
  exact ⟨by linarith only [hv, hprod, hq0, he], by linarith only [hv, hprod, hq0, he], hmean⟩

end CF.P33.R11

namespace CF.P33.R11

open Finset

variable {M : ℕ} {p q : ℕ → ℝ}

/-- The vertex with all mass at i. Only entries on the simplex matter. -/
def AtVertex (M : ℕ) (q : ℕ → ℝ) (i : ℕ) : Prop :=
  i ≤ M ∧ ∀ j ≤ M, q j = if j = i then 1 else 0

/-- Distinct positive masses force positive defect. Conversely a point mass
has identically vanishing profile. -/
theorem D_zero_iff_vertex (hq : Law M q) : D M q = 0 ↔ ∃ i, AtVertex M q i := by
  constructor
  · intro hd
    have hex : ∃ i ≤ M, 0 < q i := by
      by_contra! h
      have hz : ∑ j ∈ range (M + 1), q j = 0 := sum_eq_zero fun j hj => by
        have hj' : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact le_antisymm (h j hj') (hq.nonneg j hj')
      rw [hq.sum] at hz
      exact one_ne_zero hz
    obtain ⟨i, hi, hpos⟩ := hex
    have hz : ∀ j ≤ M, j ≠ i → q j = 0 := by
      intro j hj hji
      refine le_antisymm (le_of_not_gt fun hjpos => ?_) (hq.nonneg j hj)
      apply (D_pos hq _).ne hd.symm
      rcases lt_or_gt_of_ne hji with h | h
      · exact ⟨j, i, h, hi, hjpos, hpos⟩
      · exact ⟨i, j, h, hj, hpos, hjpos⟩
    have hi1 := hq.sum
    rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))
      (fun j hj => hz j (Nat.lt_succ_iff.mp (mem_range.mp hj)))] at hi1
    refine ⟨i, hi, fun j hj => ?_⟩
    split
    · next he => exact he.symm ▸ hi1
    · next he => exact hz j hj he
  · rintro ⟨i, hi, hqv⟩
    have hF (u : ℝ) : Fp M q u = u ^ i := by
      unfold Fp E
      rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
      · simp [hqv i hi]
      · intro j hj hji
        rw [hqv j (Nat.lt_succ_iff.mp (mem_range.mp hj)), ite_eq_right hji, zero_mul]
    refine le_antisymm (D_le fun u _ _ => ?_) (D_nonneg M q)
    rw [H, hF, hF, ← pow_mul, ← pow_mul, Nat.mul_comm 2 i, sub_self, mul_zero]

/-- The overlap with a vertex is precisely its mass under the other law. -/
theorem TV_vertex (hp : Law M p) (hq : Law M q) {i : ℕ} (hi : AtVertex M q i) :
    TV M p q = 1 - p i := by
  have him : i ∈ range (M + 1) := mem_range.mpr (Nat.lt_succ_of_le hi.1)
  have hpi : p i ≤ 1 := by
    rw [← hp.sum]
    exact single_le_sum (fun j hj => hp.nonneg j (Nat.lt_succ_iff.mp (mem_range.mp hj))) him
  have hc : common M p q = p i := by
    unfold common
    rw [sum_eq_single_of_mem i him]
    · simp [hi.2 i hi.1, min_eq_left hpi]
    · intro j hj hji
      have hle := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [hi.2 j hle, ite_eq_right hji, min_eq_right (hp.nonneg j hle)]
  linarith [common_eq hp hq]

end CF.P33.R11

namespace CF.P33.R11
open Finset
variable {M : ℕ} {p : ℕ → ℝ} {u : ℝ}

/-- The variance attains its mean-dependent bound only on the two endpoint powers. -/
theorem ends_of_var (hM : 1 ≤ M) (hp : Law M p) (hu : 0 < u) (hu1 : u < 1)
    (he : Vr M p (Yn M u) = E M p (Yn M u) * (1 - E M p (Yn M u))) :
    ∀ j ≤ M, p j = ends M (1 - E M p (Yn M u)) j := by
  let Y := Yn M u
  obtain ⟨hl, hr⟩ := Yn_mem hM hu hu1
  have hd : 0 < 1 - u ^ M := sub_pos.mpr (pow_lt_one₀ hu.le hu1 (by omega))
  have hz : ∑ j ∈ range (M + 1), p j * (Y j * (1 - Y j)) = 0 := by
    calc
      _ = E M p Y - E M p (fun j => Y j ^ 2) := by
        rw [E, E, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      _ = 0 := by
        change E M p (fun j => Y j ^ 2) - E M p Y ^ 2 = E M p Y * (1 - E M p Y) at he
        linarith
  have hint (j : ℕ) (hj : j ≤ M) (h0 : j ≠ 0) (h1 : j ≠ M) : p j = 0 := by
    have hpos : 0 < Y j :=
      div_pos (sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hu hu1 (lt_of_le_of_ne hj h1))) hd
    have hlt : Y j < 1 := (div_lt_one hd).mpr
      (sub_lt_sub_right (pow_lt_one₀ hu.le hu1 h0) _)
    have hnn : ∀ i ∈ range (M + 1), 0 ≤ p i * (Y i * (1 - Y i)) := by
      intro i hi
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact mul_nonneg (hp.nonneg i hi') (mul_nonneg (hl i hi') (sub_nonneg.mpr (hr i hi')))
    have hterm := (sum_eq_zero_iff_of_nonneg hnn).mp hz j (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (mul_eq_zero.mp hterm).resolve_right (mul_pos hpos (sub_pos.mpr hlt)).ne'
  have hend (f : ℕ → ℝ) : E M p f = p 0 * f 0 + p M * f M := by
    have hsub : ({0, M} : Finset ℕ) ⊆ range (M+1) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      apply mem_range.mpr
      omega
    rw [E, ← sum_subset hsub]
    · rw [sum_pair (by omega : (0 : ℕ) ≠ M)]
    · intro j hj hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      rw [hint j (Nat.lt_succ_iff.mp (mem_range.mp hj)) hn.1 hn.2, zero_mul]
  have hmass := hend (fun _ => 1)
  simp only [E, mul_one, hp.sum] at hmass
  have hmean := hend (Yn M u)
  rw [show Yn M u 0 = 1 by rw [Yn, pow_zero, div_self hd.ne'],
      show Yn M u M = 0 by rw [Yn, sub_self, zero_div], mul_one, mul_zero, add_zero] at hmean
  intro j hj
  by_cases h0 : j = 0
  · rw [h0, ends_zero, hmean]; ring
  by_cases h1 : j = M
  · rw [h1, ends_last hM, hmean]; linarith
  rw [ends_other h0 h1, hint j hj h0 h1]

/-- Exact profile maximum for either orientation of an endpoint mixture. -/
theorem D_of_ends (hM : 1 ≤ M) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : ∀ j ≤ M, p j = ends M t j) : D M p = CM M * (t * (1-t)) := by
  have hh (x : ℝ) : H M p x = (x * (1 - x ^ M)) ^ 2 * (t * (1 - t)) := by
    have hpow : (x ^ 2) ^ M = (x ^ M) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [H, Fp, Fp, E_congr hp, E_congr hp, E_ends hM, E_ends hM, pow_zero, pow_zero, hpow]
    ring
  refine le_antisymm (D_le fun x hx hx1 => ?_) ?_
  · rw [hh]
    exact mul_le_mul_of_nonneg_right (range_le hM hx hx1) (mul_nonneg ht (sub_nonneg.mpr ht1))
  · rw [CM_eq hM, ← hh]
    exact H_le_D (u0_pos M).le (u0_lt_one hM).le

end CF.P33.R11

namespace CF.P33.R11
open Finset
variable {M : ℕ} {p q : ℕ → ℝ} {ε : ℝ}

/-- Equality of the oriented maxima forces a common maximizing argument,
saturation of the variance difference, and saturation of the radius bound. -/
private theorem sharp_profile (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q)
    (hε : 0 < ε) (hd : TV M p q ≤ ε)
    (he : D M p - D M q = CM M * beta ε) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ H M q u = D M q ∧
      Vr M p (Yn M u) - Vr M q (Yn M u) = beta ε ∧ beta (TV M p q) = beta ε := by
  obtain ⟨u, hu0, hu1, hu⟩ := exists_max M p
  have hb := beta_pos hε
  have hC := CM_pos hM
  have hpos : 0 < H M p u := by
    rw [hu]
    linarith only [he, mul_pos hC hb, D_nonneg M q]
  have h0 := hu0.lt_of_ne (by intro h; rw [← h, H_zero] at hpos; exact lt_irrefl _ hpos)
  have h1 := hu1.lt_of_ne (by intro h; rw [h, H_one hp] at hpos; exact lt_irrefl _ hpos)
  obtain ⟨hY0,hY1⟩ := Yn_mem hM h0 h1
  let A := (u * (1 - u ^ M)) ^ 2
  have ha : 0 < A := pow_pos (mul_pos h0 (sub_pos.mpr
    (pow_lt_one₀ hu0 h1 (by omega : M ≠ 0)))) _
  let B := Vr M p (Yn M u) - Vr M q (Yn M u)
  have hv : B ≤ beta (TV M p q) := (abs_le.mp (variance_bound hp hq hY0 hY1)).2
  have hdiff : H M p u - H M q u = A * B := by
    rw [H_eq_Vr hp hM h0 h1, H_eq_Vr hq hM h0 h1, ← mul_sub]
  have hlo : CM M * beta ε ≤ A * B := by
    rw [← hdiff, hu, ← he]
    exact sub_le_sub_left (H_le_D hu0 hu1) _
  have hhi : A * beta ε ≤ CM M * beta ε :=
    mul_le_mul_of_nonneg_right (range_le hM hu0 hu1) hb.le
  have hB := le_antisymm (hv.trans (beta_mono hd))
    (le_of_mul_le_mul_left (hhi.trans hlo) ha)
  have ht := le_antisymm (beta_mono hd) (hB.symm.le.trans hv)
  refine ⟨u, h0, h1, ?_, hB, ht⟩
  have htop : H M p u - H M q u ≤ CM M * beta ε := by rw [hdiff,hB]; exact hhi
  exact le_antisymm (H_le_D hu0 hu1) (by linarith only [htop,hu,he])

private theorem small_distance (hε : ε < 1 / 2) (hd : TV M p q ≤ ε)
    (he : beta (TV M p q) = beta ε) : TV M p q = ε := by
  rw [beta_small (hd.trans hε.le), beta_small hε.le] at he
  apply hd.eq_of_not_lt
  intro hlt
  have h := mul_pos (sub_pos.mpr hlt) (show 0 < 1 - TV M p q - ε by linarith only [hd,hε])
  linarith only [h,he]

private theorem large_moments (hp : Law M p) (hq : Law M q) {Y : ℕ → ℝ}
    (h0 : ∀ j ≤ M, 0 ≤ Y j) (h1 : ∀ j ≤ M, Y j ≤ 1)
    (he : Vr M p Y - Vr M q Y = 1 / 4) :
    Vr M q Y = 0 ∧ Vr M p Y = E M p Y * (1 - E M p Y) ∧ E M p Y = 1 / 2 := by
  have hq0 := Vr_nonneg hq Y
  have hqz : Vr M q Y = 0 := by linarith only [he,hq0,Vr_le_quarter hp h0 h1]
  have h2 : E M p (fun j => Y j ^ 2) ≤ E M p Y := sum_le_sum fun j hj => by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h0 j hj', h1 j hj']) (hp.nonneg j hj')
  have hpv : Vr M p Y = 1 / 4 := by linarith only [he,hqz]
  have hv : Vr M p Y ≤ E M p Y * (1 - E M p Y) := by unfold Vr; linarith only [h2]
  have hm : E M p Y = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [hpv,hv]) (sq_nonneg _)))
  exact ⟨hqz,by rw [hpv,hm]; norm_num,hm⟩

private theorem vertex_of_zero_variance (hM : 1 ≤ M) (hq : Law M q)
    {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (hm : H M q u = D M q)
    (hv : Vr M q (Yn M u) = 0) : ∃ i, AtVertex M q i := by
  apply (D_zero_iff_vertex hq).mp
  rw [← hm,H_eq_Vr hq hM h0 h1,hv,mul_zero]

end CF.P33.R11

namespace CF.P33.R11
variable {M : ℕ} {p q : ℕ → ℝ} {ε : ℝ}

/-- The equality cases of §7, ordered with the larger value first.
For a saturated radius, an interior vertex costs exactly one. -/
def EqualityCases (M : ℕ) (p q : ℕ → ℝ) (ε : ℝ) : Prop :=
  (ε = 0 ∧ ∀ j ≤ M, p j = q j) ∨
  (0 < ε ∧ ε < 1 / 2 ∧
    ((AtVertex M q 0 ∧ ∀ j ≤ M, p j = ends M ε j) ∨
     (AtVertex M q M ∧ ∀ j ≤ M, p j = ends M (1 - ε) j))) ∨
  (1 / 2 ≤ ε ∧ (∀ j ≤ M, p j = ends M (1 / 2) j) ∧
    ∃ i, AtVertex M q i ∧ (i = 0 ∨ i = M ∨ 1 ≤ ε))

private theorem cases_necessary (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q)
    (hε : 0 ≤ ε) (hd : TV M p q ≤ ε)
    (he : D M p - D M q = CM M * beta ε) :
    EqualityCases M p q ε := by
  rcases hε.eq_or_lt with hz | hpos
  · exact Or.inl ⟨hz.symm, eq_of_TV_zero (le_antisymm (hd.trans hz.ge) (TV_nonneg M p q))⟩
  obtain ⟨u,h0,h1,hm,hv,hb⟩ := sharp_profile hM hp hq hpos hd he
  obtain ⟨hY0,hY1⟩ := Yn_mem hM h0 h1
  right
  rcases lt_or_ge ε (1 / 2) with hs | hs
  · left
    refine ⟨hpos,hs,?_⟩
    have ht := small_distance hs hd hb
    obtain ⟨hq0,hp0,hmean⟩ := small_moments hp hq hY0 hY1 (ht.symm ▸ hpos)
      (ht.symm ▸ hs) (hv.trans hb.symm)
    obtain ⟨i,hi⟩ := vertex_of_zero_variance hM hq h0 h1 hm hq0
    have hpi : p i = 1 - ε := by linarith only [ht,TV_vertex hp hq hi]
    have hpends := ends_of_var hM hp h0 h1 hp0
    rw [ht] at hmean
    rcases hmean with h | h
    · rw [h] at hpends
      have hiM : i = M := by
        by_contra hn
        rw [hpends i hi.1] at hpi
        by_cases hz : i = 0
        · rw [hz, ends_zero] at hpi; linarith only [hpi,hs]
        · rw [ends_other hz hn] at hpi; linarith only [hpi,hs]
      exact Or.inr ⟨hiM ▸ hi, hpends⟩
    · rw [h, sub_sub_cancel] at hpends
      have hi0 : i = 0 := by
        by_contra hz
        rw [hpends i hi.1] at hpi
        by_cases hn : i = M
        · rw [hn, ends_last hM] at hpi; linarith only [hpi,hs]
        · rw [ends_other hz hn] at hpi; linarith only [hpi,hs]
      exact Or.inl ⟨hi0 ▸ hi, hpends⟩
  · right
    rw [beta_large hs] at hv
    obtain ⟨hq0,hp0,hmean⟩ := large_moments hp hq hY0 hY1 hv
    have hpends := ends_of_var hM hp h0 h1 hp0
    rw [hmean, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpends
    obtain ⟨i,hi⟩ := vertex_of_zero_variance hM hq h0 h1 hm hq0
    refine ⟨hs,hpends,i,hi,?_⟩
    by_cases hz : i = 0
    · exact Or.inl hz
    by_cases hn : i = M
    · exact Or.inr (Or.inl hn)
    rw [TV_vertex hp hq hi,hpends i hi.1,ends_other hz hn,sub_zero] at hd
    exact Or.inr (Or.inr hd)

private theorem cases_sufficient (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q)
    (hc : EqualityCases M p q ε) :
    TV M p q ≤ ε ∧ D M p - D M q = CM M * beta ε := by
  rcases hc with ⟨rfl,he⟩ | ⟨hε,hs,he⟩ | ⟨hs,he,i,hi,hidx⟩
  · have ht : TV M p q = 0 := by
      unfold TV
      rw [Finset.sum_eq_zero (fun j hj => by
        rw [he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),sub_self,abs_zero]),zero_div]
    refine ⟨ht.le,?_⟩
    have h := D_sub_le hM hp hq
    rw [ht,beta_small (by norm_num : (0:ℝ) ≤ 1 / 2),zero_mul,mul_zero] at h
    rw [beta_small (by norm_num : (0:ℝ) ≤ 1 / 2),zero_mul,mul_zero]
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · rw [beta_small hs.le]
    rcases he with ⟨hi,hpends⟩ | ⟨hi,hpends⟩
    · rw [TV_vertex hp hq hi,hpends 0 hi.1,ends_zero,sub_sub_cancel,
          (D_zero_iff_vertex hq).mpr ⟨_,hi⟩,sub_zero,D_of_ends hM hε.le (by linarith) hpends]
      exact ⟨le_rfl,rfl⟩
    · rw [TV_vertex hp hq hi,hpends M hi.1,ends_last hM,sub_sub_cancel,
          (D_zero_iff_vertex hq).mpr ⟨_,hi⟩,sub_zero,
          D_of_ends hM (by linarith : 0 ≤ 1 - ε) (by linarith) hpends]
      exact ⟨le_rfl,by ring⟩
  · refine ⟨?_,?_⟩
    · rw [TV_vertex hp hq hi]
      rcases hidx with hz | hn | hge
      · rw [hz,he 0 (Nat.zero_le _),ends_zero,sub_sub_cancel]; exact hs
      · rw [hn,he M le_rfl,ends_last hM]; linarith only [hs]
      · linarith only [hp.nonneg i hi.1,hge]
    · rw [beta_large hs,(D_zero_iff_vertex hq).mpr ⟨_,hi⟩,sub_zero,
          D_of_ends hM (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num) he]
      ring

/-- §7, with the larger maximum first. Feasibility is part of the equivalence. -/
theorem ordered_equality_iff (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q) (hε : 0 ≤ ε) :
    (TV M p q ≤ ε ∧ D M p - D M q = CM M * beta ε) ↔ EqualityCases M p q ε :=
  ⟨fun h => cases_necessary hM hp hq hε h.1 h.2, cases_sufficient hM hp hq⟩

/-- P33 §7 (the equality discussion following (14)), including both
orders of the laws and both boundary radii. -/
theorem modulus_equality_iff (hM : 1 ≤ M) (hp : Law M p) (hq : Law M q) (hε : 0 ≤ ε) :
    (TV M p q ≤ ε ∧ |D M p - D M q| = CM M * beta ε) ↔
      EqualityCases M p q ε ∨ EqualityCases M q p ε := by
  rw [← ordered_equality_iff hM hp hq hε, ← ordered_equality_iff hM hq hp hε,
    TV_comm M q p, ← and_or_left]
  have hb := mul_nonneg (CM_pos hM).le (beta_nonneg hε)
  rw [abs_eq hb]
  constructor
  · rintro ⟨hd,h | h⟩
    · exact ⟨hd,Or.inl h⟩
    · exact ⟨hd,Or.inr (by linarith only [h])⟩
  · rintro ⟨hd,h | h⟩
    · exact ⟨hd,Or.inl h⟩
    · exact ⟨hd,Or.inr (by linarith only [h])⟩

end CF.P33.R11
