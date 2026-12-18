import CF.P01.EqualAngleAMGM

/-!
# P01 A4: equality in the boundary-safe AM-GM/Jensen reduction

No old theorem is replaced. All endpoints 0 and pi/2 are included.
This is angular rigidity only, not the classification of joint probability laws.
-/

namespace CF.P01

/-- Equality in uniform cosine Jensen is precisely constancy of the angles. -/
theorem cosine_uniform_mean_eq_iff
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) =
        (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) ↔
      ∀ i j, θ i = θ j := by
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 < 1 / (d : ℝ) := by
    intro i hi
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      θ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro i hi
    exact ⟨by linarith [(hθ i).1, Real.pi_pos], (hθ i).2⟩
  have hs (x : Fin d → ℝ) :
      (∑ i : Fin d, (1 / (d : ℝ)) * x i) = (∑ i : Fin d, x i) / (d : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  have hj := strictConcaveOn_cos_Icc.map_sum_eq_iff_of_pos
    (t := Finset.univ) (w := fun _ : Fin d => 1 / (d : ℝ))
    (p := θ) hw (uniform_cosine_weights_sum hd) hm
  simpa only [smul_eq_mul, hs, Finset.mem_univ, forall_true_left] using hj

/-- Equality between the endpoints of the AM-GM/Jensen chain. -/
theorem cosine_equal_angle_majorization_eq_iff
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∏ i : Fin d, Real.cos (θ i)) =
        Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) ^ d ↔
      ∀ i j, θ i = θ j := by
  have hc : ∀ i, 0 ≤ Real.cos (θ i) := by
    intro i
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(hθ i).1, Real.pi_pos], (hθ i).2⟩
  have ha : 0 ≤ (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i hi => hc i)) (Nat.cast_nonneg _)
  constructor
  · intro he
    have hgm := finite_uniform_amgm hd (fun i => Real.cos (θ i)) hc
    have hj := cosine_uniform_mean_le hd θ hθ
    have heq : Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) =
        (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) := by
      apply le_antisymm _ hj
      by_contra hnot
      have hlt := pow_lt_pow_left₀ (lt_of_not_ge hnot) ha (Nat.ne_of_gt hd)
      rw [he] at hgm
      exact (not_lt_of_ge hgm) hlt
    exact (cosine_uniform_mean_eq_iff hd θ hθ).mp heq
  · intro he
    let k : Fin d := ⟨0, hd⟩
    have hfun : θ = fun _ => θ k := funext (fun i => he i k)
    rw [hfun]
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)]

/-- Unequal angles give a strict loss, including boundary configurations. -/
theorem cosine_equal_angle_majorization_strict_iff
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∏ i : Fin d, Real.cos (θ i)) <
        Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) ^ d ↔
      ∃ i j, θ i ≠ θ j := by
  classical
  have hle := cosine_equal_angle_majorization hd θ hθ
  constructor
  · intro hlt
    by_contra hn
    push_neg at hn
    exact hlt.ne ((cosine_equal_angle_majorization_eq_iff hd θ hθ).mpr hn)
  · rintro ⟨i, j, hij⟩
    refine (lt_iff_le_and_ne).mpr ⟨hle, ?_⟩
    intro he
    exact hij ((cosine_equal_angle_majorization_eq_iff hd θ hθ).mp he i j)

end CF.P01
