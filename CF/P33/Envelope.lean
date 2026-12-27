module

public import CF.P33.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic


@[expose] public section

/-! # P33 · The first variation of the maximum

If the maximizer is unique the maximum is differentiable in the law, and the derivative is that of
the profile at the fixed maximizer. -/

namespace CF.P33

open Finset Filter Topology

variable {M : ℕ} {p d : ℕ → ℝ}

/-- The centred powers `ℓ_j = u² (u^j - F(u))²`. -/
def ell (M : ℕ) (p : ℕ → ℝ) (u : ℝ) (j : ℕ) : ℝ := u ^ 2 * (u ^ j - Fp M p u) ^ 2

/-- The derivative of the maximum in the direction `d`. -/
noncomputable def dD (M : ℕ) (p d : ℕ → ℝ) : ℝ := deriv (fun h : ℝ => D M fun j => p j + h * d j) 0

theorem E_add_smul (h : ℝ) (f : ℕ → ℝ) :
    E M (fun j => p j + h * d j) f = E M p f + h * E M d f := by
  rw [E, E, E, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

theorem centred_sum (d : ℕ → ℝ) (u φ : ℝ) : E M d (fun j => u ^ 2 * (u ^ j - φ) ^ 2) =
    u ^ 2 * (Fp M d (u ^ 2) - 2 * φ * Fp M d u) + u ^ 2 * φ ^ 2 * ∑ j ∈ range (M + 1), d j := by
  simp only [Fp, E, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem ell_sum (u : ℝ) (hd : ∑ j ∈ range (M + 1), d j = 0) : E M d (ell M p u) =
    u ^ 2 * (Fp M d (u ^ 2) - 2 * Fp M p u * Fp M d u) := by
  have h1 : E M d (ell M p u) = u ^ 2 * (Fp M d (u ^ 2) - 2 * Fp M p u * Fp M d u) +
      u ^ 2 * Fp M p u ^ 2 * ∑ j ∈ range (M + 1), d j := centred_sum _ _ _
  rw [h1, hd]; ring

/-- The value in the same coordinates. -/
theorem H_eq_ell (hp : Law M p) (u : ℝ) : H M p u = E M p (ell M p u) := by
  have h1 : E M p (ell M p u) = u ^ 2 * (Fp M p (u ^ 2) - 2 * Fp M p u * Fp M p u) +
      u ^ 2 * Fp M p u ^ 2 * ∑ j ∈ range (M + 1), p j := centred_sum _ _ _
  rw [h1, hp.sum, H]; ring

theorem H_perturb (hd : ∑ j ∈ range (M + 1), d j = 0) (h u : ℝ) :
    H M (fun j => p j + h * d j) u =
      H M p u + h * E M d (ell M p u) - h ^ 2 * (u * Fp M d u) ^ 2 := by
  rw [ell_sum u hd, H, H, Fp, Fp, E_add_smul, E_add_smul]
  simp only [Fp]; ring

/-- **The envelope formula** `∂_d D(p) = ∑ d_j ℓ_j`. -/
theorem hasDerivAt_D (hd : ∑ j ∈ range (M + 1), d j = 0) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hu : H M p u = D M p) (huniq : ∀ v, 0 ≤ v → v ≤ 1 → H M p v = D M p → v = u) :
    HasDerivAt (fun h : ℝ => D M fun j => p j + h * d j) (E M d (ell M p u)) 0 := by
  set A : ℝ → ℝ := fun v => E M d (ell M p v) with hA
  set B : ℝ → ℝ := fun v => (v * Fp M d v) ^ 2 with hB
  have hAc : Continuous A := by unfold A E ell Fp E; fun_prop
  have hBc : Continuous B := by unfold B Fp E; fun_prop
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hAc.continuousOn
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hBc.continuousOn
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 ⟨le_rfl, zero_le_one⟩)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  have hB0 : ∀ v, 0 ≤ B v := fun v => sq_nonneg _
  have hBle : ∀ v, 0 ≤ v → v ≤ 1 → B v ≤ c := fun v h2 h3 =>
    (le_abs_self _).trans (hc v ⟨h2, h3⟩)
  have hf : ∀ h v, H M (fun j => p j + h * d j) v = H M p v + h * A v - h ^ 2 * B v :=
    fun h v => H_perturb hd h v
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  -- away from the maximizer the profile has a gap
  set K := {v : ℝ | v ∈ Set.Icc (0 : ℝ) 1 ∧ ε / 2 ≤ |A v - A u|} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((hAc.sub continuous_const).abs))
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > 0, ∀ v ∈ K, H M p v ≤ D M p - γ := by
    rcases K.eq_empty_or_nonempty with h2 | h2
    · exact ⟨1, one_pos, fun v hv => by rw [h2] at hv; exact absurd hv (Set.notMem_empty v)⟩
    · obtain ⟨v, hv, hmax⟩ := hKc.exists_isMaxOn h2 (continuous_H M p).continuousOn
      have h3 : H M p v < D M p := (H_le_D hv.1.1 hv.1.2).lt_of_ne fun h => by
        have h4 := huniq v hv.1.1 hv.1.2 h
        have h5 := hv.2
        rw [h4, sub_self, abs_zero] at h5; linarith
      exact ⟨D M p - H M p v, sub_pos.2 h3, fun x hx => by have := hmax hx; simp at this; linarith⟩
  have hδ : 0 < min (min 1 (γ / (2 * a + c + 1))) (ε / (2 * (c + 1))) :=
    lt_min (lt_min one_pos (by positivity)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff, lt_min_iff] at hh
  obtain ⟨⟨hh1, hh2⟩, hh3⟩ := hh
  rw [lt_div_iff₀ (by positivity)] at hh2 hh3
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul, Real.norm_eq_abs]
  have hsq : h ^ 2 = |h| * |h| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg h), sq]
  have habs := abs_nonneg h
  -- the lower bound
  have hlow : D M p + h * A u - h ^ 2 * B u ≤ D M fun j => p j + h * d j := by
    have := H_le_D (M := M) (p := fun j => p j + h * d j) h0 h1
    rwa [hf, hu] at this
  have hsmall : h ^ 2 * c ≤ ε / 2 * |h| := by
    rw [hsq]; nlinarith
  -- the upper bound
  obtain ⟨v, hv0, hv1, hv⟩ := exists_max M fun j => p j + h * d j
  have hvK : v ∉ K := fun hvK => by
    have h2 := hgap v hvK
    rw [hf] at hv
    have h3 : |h * A v| ≤ |h| * a := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha v ⟨hv0, hv1⟩) habs
    have h4 : |h * A u| ≤ |h| * a := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha u ⟨h0, h1⟩) habs
    have h5 := (abs_le.1 h3).2
    have h6 := (abs_le.1 h4).1
    have h7 := mul_nonneg (sq_nonneg h) (hB0 v)
    have h8 : h ^ 2 * B u ≤ |h| * c := by
      rw [hsq]
      calc |h| * |h| * B u ≤ |h| * 1 * c := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hh1.le habs) (hBle u h0 h1) (hB0 u) (by linarith)
        _ = |h| * c := by ring
    nlinarith
  have hAv : |A v - A u| < ε / 2 := by
    by_contra h2
    exact hvK ⟨⟨hv0, hv1⟩, not_lt.1 h2⟩
  have hup : D M (fun j => p j + h * d j) ≤ D M p + h * A u + |h| * (ε / 2) := by
    rw [← hv, hf]
    have h2 := H_le_D (M := M) (p := p) hv0 hv1
    have h3 := mul_nonneg (sq_nonneg h) (hB0 v)
    have h4 : h * (A v - A u) ≤ |h| * (ε / 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAv.le habs
    linarith
  have h2 : h ^ 2 * B u ≤ h ^ 2 * c := mul_le_mul_of_nonneg_left (hBle u h0 h1) (sq_nonneg h)
  have hzero : (fun j => p j) = p := rfl
  rw [hzero, abs_le]
  constructor <;> nlinarith

end CF.P33
