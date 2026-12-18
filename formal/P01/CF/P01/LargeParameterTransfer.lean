import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring

/-!
# P01 A13: analytic transfer of large-parameter remainders

These lemmas isolate the asymptotic algebra used after the mean-value theorem
and Taylor's theorem. Their hypotheses retain exact residual orders.
-/

namespace CF.P01.LargeParameter

open Filter Asymptotics
open scoped Topology

theorem inv_pow_isBigO_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun p : ℝ => (1 / p) ^ n) =O[atTop] (fun p => (1 / p) ^ m) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp0 : 0 < p := by linarith
  have hi0 : 0 ≤ 1 / p := by positivity
  have hi1 : 1 / p ≤ 1 := (div_le_one hp0).2 hp
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hi0 _), one_mul] using
    pow_le_pow_of_le_one hi0 hi1 hmn

theorem curvature_eventually_neg {K : ℝ → ℝ}
    (hK : (fun p => K p + p ^ 2) =O[atTop] (fun p => p)) :
    ∀ᶠ p in atTop, K p ≤ -(p ^ 2 / 2) ∧ K p ≠ 0 := by
  obtain ⟨C, hC, hb⟩ := hK.exists_pos
  filter_upwards [hb.bound, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * C)] with p hb hp hpc
  have hp0 : 0 < p := by linarith
  have hupper : K p + p ^ 2 ≤ C * p := by
    have h := (abs_le.mp (by simpa only [Real.norm_eq_abs, abs_of_pos hp0] using hb)).2
    exact h
  have hc : C * p ≤ p ^ 2 / 2 := by
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hpc)]
  have hk : K p ≤ -(p ^ 2 / 2) := by linarith
  refine ⟨hk, ?_⟩
  have : K p < 0 := lt_of_le_of_lt hk (by nlinarith [sq_pos_of_pos hp0])
  exact this.ne

theorem inverse_curvature_isBigO {K : ℝ → ℝ}
    (hK : (fun p => K p + p ^ 2) =O[atTop] (fun p => p)) :
    (fun p => (K p)⁻¹) =O[atTop] (fun p => (1 / p) ^ 2) := by
  have hlow : (fun p : ℝ => p ^ 2) =O[atTop] K := by
    apply IsBigO.of_bound 2
    filter_upwards [curvature_eventually_neg hK] with p hp
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg p)]
    have ha := le_abs_self (-K p)
    rw [abs_neg] at ha
    linarith [hp.1]
  have hz : ∀ᶠ p : ℝ in atTop, p ^ 2 = 0 → K p = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp hz
    have hp0 : 0 < p := by linarith
    nlinarith [sq_pos_of_pos hp0]
  simpa only [one_div, inv_pow] using hlow.inv_rev hz

theorem leading_isBigO {f : ℝ → ℝ} {a : ℝ} {n : ℕ}
    (h : (fun p => f p - a * (1 / p) ^ n) =O[atTop]
      (fun p => (1 / p) ^ (n + 1))) :
    f =O[atTop] (fun p => (1 / p) ^ n) := by
  have hr := h.trans (inv_pow_isBigO_of_le (Nat.le_succ n))
  have hl := (isBigO_refl (fun p : ℝ => (1 / p) ^ n) atTop).const_mul_left a
  exact (hr.add hl).congr_left (fun p => by ring)

theorem multiply_leading_expansions {f g : ℝ → ℝ} {a b : ℝ} {m n : ℕ}
    (hf : (fun p => f p - a * (1 / p) ^ m) =O[atTop]
      (fun p => (1 / p) ^ (m + 1)))
    (hg : (fun p => g p - b * (1 / p) ^ n) =O[atTop]
      (fun p => (1 / p) ^ (n + 1))) :
    (fun p => f p * g p - (a * b) * (1 / p) ^ (m + n)) =O[atTop]
      (fun p => (1 / p) ^ (m + n + 1)) := by
  have h₁ : (fun p => (f p - a * (1 / p) ^ m) * g p) =O[atTop]
      (fun p => (1 / p) ^ (m + n + 1)) :=
    (hf.mul (leading_isBigO hg)).congr_right (fun p => by
      rw [← pow_add]
      congr 1
      omega)
  have h₂ : (fun p => (a * (1 / p) ^ m) *
      (g p - b * (1 / p) ^ n)) =O[atTop]
      (fun p => (1 / p) ^ (m + n + 1)) :=
    (((isBigO_refl (fun p : ℝ => (1 / p) ^ m) atTop).const_mul_left a).mul hg).congr_right
      (fun p => by rw [← pow_add, Nat.add_assoc])
  exact (h₁.add h₂).congr_left (fun p => by rw [pow_add]; ring)

theorem parameter_pow_mul_isBigO_inv_pow {f : ℝ → ℝ} {m n : ℕ}
    (h : f =O[atTop] (fun p => (1 / p) ^ (m + n))) :
    (fun p => p ^ m * f p) =O[atTop] (fun p => (1 / p) ^ n) := by
  apply ((isBigO_refl (fun p : ℝ => p ^ m) atTop).mul h).congr'
    Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp0 : p ≠ 0 := by linarith
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel hp0, one_pow, one_mul]

theorem stationary_displacement_expansion {S K H : ℝ → ℝ} {a : ℝ}
    (hS : (fun p => S p - a * (1 / p)) =O[atTop] (fun p => (1 / p) ^ 2))
    (hK : (fun p => K p + p ^ 2) =O[atTop] (fun p => p))
    (hstationary : ∀ᶠ p in atTop, S p + K p * H p = 0) :
    (fun p => H p - a * (1 / p) ^ 3) =O[atTop] (fun p => (1 / p) ^ 4) := by
  have hkprod : (fun p => (1 / p) ^ 3 * (K p + p ^ 2)) =O[atTop]
      (fun p => (1 / p) ^ 2) := by
    apply ((isBigO_refl (fun p : ℝ => (1 / p) ^ 3) atTop).mul hK).congr'
      Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0] <;> ring
  have hn := hS.neg_left.sub (hkprod.const_mul_left a)
  have hprod := hn.mul (inverse_curvature_isBigO hK)
  apply hprod.congr'
  · filter_upwards [hstationary, curvature_eventually_neg hK,
      eventually_ge_atTop (1 : ℝ)] with p hs hk hp
    have hp0 : p ≠ 0 := by linarith
    have hh : H p = -S p / K p := by
      apply (eq_div_iff hk.2).2
      nlinarith [hs]
    rw [hh]
    field_simp [hp0, hk.2] <;> ring
  · exact Filter.Eventually.of_forall (fun p => by ring)

theorem taylor_gain_expansion {S K H G : ℝ → ℝ} {a : ℝ}
    (hS : (fun p => S p - a * (1 / p)) =O[atTop] (fun p => (1 / p) ^ 2))
    (hH : (fun p => H p - a * (1 / p) ^ 3) =O[atTop] (fun p => (1 / p) ^ 4))
    (hK : (fun p => K p + p ^ 2) =O[atTop] (fun p => p))
    (hTaylor : ∀ᶠ p in atTop, G p = S p * H p + K p * H p ^ 2 / 2) :
    (fun p => G p - (a ^ 2 / 2) * (1 / p) ^ 4) =O[atTop]
      (fun p => (1 / p) ^ 5) := by
  have hs : (fun p => S p - a * (1 / p) ^ 1) =O[atTop]
      (fun p => (1 / p) ^ (1 + 1)) := by simpa only [pow_one] using hS
  have hprod : (fun p => S p * H p - a ^ 2 * (1 / p) ^ 4) =O[atTop]
      (fun p => (1 / p) ^ 5) := by
    simpa only [pow_two] using multiply_leading_expansions hs hH
  have hsquare : (fun p => H p ^ 2 - a ^ 2 * (1 / p) ^ 6) =O[atTop]
      (fun p => (1 / p) ^ 7) := by
    simpa only [pow_two] using multiply_leading_expansions hH hH
  have hscaled := parameter_pow_mul_isBigO_inv_pow (m := 2) (n := 5) hsquare
  have hhbound : (fun p => H p ^ 2) =O[atTop] (fun p => (1 / p) ^ 6) :=
    ((leading_isBigO hH).pow 2).congr_right (fun p => by ring)
  have hkr : (fun p => (K p + p ^ 2) * H p ^ 2) =O[atTop]
      (fun p => (1 / p) ^ 5) := by
    apply (hK.mul hhbound).congr' Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0] <;> ring
  have hquad : (fun p => K p * H p ^ 2 + a ^ 2 * (1 / p) ^ 4) =O[atTop]
      (fun p => (1 / p) ^ 5) := by
    apply (hkr.sub hscaled).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0] <;> ring
  apply (hprod.add (hquad.const_mul_left (1 / 2))).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hTaylor] with p hp
  rw [hp]
  ring

end CF.P01.LargeParameter
