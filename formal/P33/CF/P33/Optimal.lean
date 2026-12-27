import CF.P33.Response
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Monoid

/-! # P33 · Corollary 6.2: the optimal rational direction -/

namespace CF.P33

open Finset IntermediateField

variable {M : ℕ} {p : ℕ → ℝ} {ι : Type*}

/-- The real space of zero-sum directions cut out by rational linear equations. -/
def RatSpace (M : ℕ) (A : ι → ℕ → ℚ) : Set (ℕ → ℝ) :=
  {d | (∀ j, M < j → d j = 0) ∧ ∑ j ∈ range (M + 1), d j = 0 ∧
    ∀ i, ∑ j ∈ range (M + 1), (A i j : ℝ) * d j = 0}

/-- The `ℓ¹` norm of a direction. -/
def l1 (M : ℕ) (d : ℕ → ℝ) : ℝ := ∑ j ∈ range (M + 1), |d j|

/-- The sign of a real number as an integer. -/
noncomputable def sg (x : ℝ) : ℤ := if x < 0 then -1 else if 0 < x then 1 else 0

theorem sg_neg {x : ℝ} (h : x < 0) : sg x = -1 := if_pos h

theorem sg_pos {x : ℝ} (h : 0 < x) : sg x = 1 := by rw [sg, if_neg (by linarith), if_pos h]

/-- The feasible directions. -/
def feasible (M : ℕ) (A : ι → ℕ → ℚ) : Set (ℕ → ℝ) := {d | d ∈ RatSpace M A ∧ l1 M d ≤ 2}

theorem E_comb (f d e : ℕ → ℝ) (x y : ℝ) :
    E M (fun j => x * d j + y * e j) f = x * E M d f + y * E M e f := by
  simp only [E, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

theorem ratSpace_comb {A : ι → ℕ → ℚ} {d e : ℕ → ℝ} (hd : d ∈ RatSpace M A) (he : e ∈ RatSpace M A)
    (x y : ℝ) : (fun j => x * d j + y * e j) ∈ RatSpace M A := by
  obtain ⟨h1, h2, h3⟩ := hd
  obtain ⟨h4, h5, h6⟩ := he
  refine ⟨fun j hj => by simp [h1 j hj, h4 j hj], ?_, fun i => ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2, h5]; ring
  · have : ∑ j ∈ range (M + 1), (A i j : ℝ) * (x * d j + y * e j) =
        x * ∑ j ∈ range (M + 1), (A i j : ℝ) * d j + y * ∑ j ∈ range (M + 1), (A i j : ℝ) * e j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this, h3 i, h6 i]; ring

/-- A `ℚ`-linear functional on `ℝ` maps the space to its rational points. -/
theorem ratSpace_apply {A : ι → ℕ → ℚ} {d : ℕ → ℝ} (hd : d ∈ RatSpace M A) (φ : ℝ →ₗ[ℚ] ℚ) :
    (fun j => ((φ (d j) : ℚ) : ℝ)) ∈ RatSpace M A := by
  obtain ⟨h1, h2, h3⟩ := hd
  refine ⟨fun j hj => by simp [h1 j hj], ?_, fun i => ?_⟩
  · have := congrArg φ h2
    rw [map_sum, map_zero] at this
    show ∑ j ∈ range (M + 1), ((φ (d j) : ℚ) : ℝ) = 0
    exact_mod_cast this
  · have := congrArg φ (h3 i)
    rw [map_sum, map_zero] at this
    have h4 : ∀ j, φ ((A i j : ℝ) * d j) = A i j * φ (d j) := fun j => by
      rw [← Rat.smul_def, map_smul, smul_eq_mul]
    simp only [h4] at this
    show ∑ j ∈ range (M + 1), (A i j : ℝ) * ((φ (d j) : ℚ) : ℝ) = 0
    exact_mod_cast this

theorem compact_feasible (A : ι → ℕ → ℚ) : IsCompact (feasible M A) := by
  have hbox : IsCompact (Set.univ.pi fun _ : ℕ => Set.Icc (-2 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun d hd => ?_
  · have hc : ∀ j : ℕ, Continuous fun d : ℕ → ℝ => d j := fun j => continuous_apply j
    have e1 : feasible M A = (⋂ j, ⋂ (_ : M < j), {d : ℕ → ℝ | d j = 0}) ∩
        ({d | ∑ j ∈ range (M + 1), d j = 0} ∩
          (⋂ i, {d | ∑ j ∈ range (M + 1), (A i j : ℝ) * d j = 0})) ∩ {d | l1 M d ≤ 2} := by
      ext d; simp [feasible, RatSpace]
    rw [e1]
    refine ((isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hc j) continuous_const).inter
      ((isClosed_eq (continuous_finsetSum _ fun j _ => hc j) continuous_const).inter
        (isClosed_iInter fun i => isClosed_eq
          (continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)) continuous_const))).inter
      (isClosed_le (continuous_finsetSum _ fun j _ => (hc j).abs) continuous_const)
  · intro j _
    obtain ⟨⟨h1, -, -⟩, h2⟩ := hd
    rcases Nat.lt_or_ge M j with h3 | h3
    · rw [h1 j h3]; constructor <;> norm_num
    · have := single_le_sum (f := fun j => |d j|) (fun j _ => abs_nonneg _)
        (mem_range.2 (by omega : j < M + 1))
      exact abs_le.1 (this.trans h2)

/-- **Corollary 6.2.** On a nonzero space of zero-sum directions defined by rational equations the
derivative of the value has a unique maximizer among the directions of `ℓ¹` norm at most two. The
maximum is positive, the maximizer is rational and a vertex, and the maximum generates the field. -/
theorem InClass.optimal (hM : 3 ≤ M) (hp : InClass M p) (A : ι → ℕ → ℚ)
    (hne : ∃ d ∈ RatSpace M A, d ≠ 0) :
    ∃ d ∈ feasible M A, 0 < dD M p d ∧ (∀ e ∈ feasible M A, dD M p e ≤ dD M p d) ∧
      (∀ e ∈ feasible M A, dD M p e = dD M p d → e = d) ∧ (∀ j, ∃ q : ℚ, d j = q) ∧
      d ∈ Set.extremePoints ℝ (feasible M A) ∧ ℚ⟮dD M p d⟯ = ℚ⟮D M p⟯ := by
  obtain ⟨u, h0, h1, hu⟩ := exists_max M p
  set f := ell M p u with hf
  have hval : ∀ d ∈ RatSpace M A, dD M p d = E M d f := fun d hd => (hp.dD_eq hM h0 h1 hu hd.2.1).2
  have hirr : ∀ e : ℕ → ℚ, (∃ j ≤ M, e j ≠ 0) → E M (fun j => (e j : ℝ)) f ≠ 0 := fun e he => by
    have := hp.irrational hM h0 h1 hu he 0
    simpa using this
  -- a rational nonzero direction
  obtain ⟨v, hv, hv0⟩ := hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv0 (funext hcon)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ (v j₀) ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hj₀ ((Module.forall_dual_apply_eq_zero_iff ℚ (v j₀)).1 hcon)
  have hj₀M : j₀ ≤ M := by
    by_contra h; exact hj₀ (hv.1 j₀ (by omega))
  have hratv := ratSpace_apply hv φ
  have hEv := hirr (fun j => φ (v j)) ⟨j₀, hj₀M, hφ⟩
  -- the maximum
  have hzero : (fun _ => 0 : ℕ → ℝ) ∈ feasible M A := ⟨⟨by simp, by simp, by simp⟩, by simp [l1]⟩
  have hcont : Continuous fun d : ℕ → ℝ => E M d f :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const
  obtain ⟨d, hd, hmax⟩ := (compact_feasible (M := M) A).exists_isMaxOn ⟨_, hzero⟩ hcont.continuousOn
  have hmax' : ∀ e ∈ feasible M A, E M e f ≤ E M d f := fun e he => hmax he
  -- scaling into the feasible set
  have hscale : ∀ e ∈ RatSpace M A, ∃ t : ℝ, 0 < t ∧ (fun j => t * e j) ∈ feasible M A ∧
      (fun j => -t * e j) ∈ feasible M A := by
    intro e he
    have hl : 0 ≤ l1 M e := sum_nonneg fun _ _ => abs_nonneg _
    have key : ∀ t : ℝ, |t| = 1 / (l1 M e + 1) → (fun j => t * e j) ∈ feasible M A := fun t ht => by
      refine ⟨by simpa using ratSpace_comb he he t 0, ?_⟩
      have : l1 M (fun j => t * e j) = |t| * l1 M e := by simp only [l1, abs_mul, mul_sum]
      rw [this, ht, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    have hpos : 0 < 1 / (l1 M e + 1) := by positivity
    exact ⟨_, hpos, key _ (abs_of_pos hpos), key _ (by rw [abs_neg, abs_of_pos hpos])⟩
  have hEmul : ∀ (t : ℝ) (e : ℕ → ℝ), E M (fun j => t * e j) f = t * E M e f := fun t e => by
    simp only [E, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hpos : 0 < E M d f := by
    obtain ⟨t, ht, h2, h3⟩ := hscale _ hratv
    have h4 := hmax' _ h2
    have h5 := hmax' _ h3
    rw [hEmul] at h4 h5
    rcases lt_or_gt_of_ne hEv with h6 | h6
    · nlinarith
    · nlinarith
  -- every maximizer is rational
  have hrat : ∀ d ∈ feasible M A, (∀ e ∈ feasible M A, E M e f ≤ E M d f) → ∀ j, ∃ q : ℚ, d j = q := by
    intro d hd hmax'
    have hpos : 0 < E M d f := by
      obtain ⟨t, ht, h2, h3⟩ := hscale _ hratv
      have h4 := hmax' _ h2
      have h5 := hmax' _ h3
      rw [hEmul] at h4 h5
      rcases lt_or_gt_of_ne hEv with h6 | h6
      · nlinarith
      · nlinarith
    -- the norm constraint is active
    have hnorm : l1 M d = 2 := by
      refine le_antisymm hd.2 (not_lt.1 fun hlt => ?_)
      have hl : 0 ≤ l1 M d := sum_nonneg fun _ _ => abs_nonneg _
      have hc : 1 < 2 / (l1 M d + (2 - l1 M d) / 2) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      set c := 2 / (l1 M d + (2 - l1 M d) / 2)
      have h2 : (fun j => c * d j) ∈ feasible M A := by
        refine ⟨by simpa using ratSpace_comb hd.1 hd.1 c 0, ?_⟩
        have : l1 M (fun j => c * d j) = c * l1 M d := by
          simp only [l1, abs_mul, mul_sum, abs_of_pos (by linarith : 0 < c)]
        rw [this, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
      have h3 := hmax' _ h2
      rw [hEmul] at h3
      nlinarith
    -- no rational direction is compatible with the signs of the maximizer
    have hcomp : ∀ e : ℕ → ℚ, (fun j => (e j : ℝ)) ∈ RatSpace M A → (∀ j, d j = 0 → e j = 0) →
        ∑ j ∈ range (M + 1), ((sg (d j) : ℤ) : ℝ) * e j = 0 → ∀ j, e j = 0 := by
      intro e he hsupp hsgn
      by_contra hcon
      push Not at hcon
      obtain ⟨j₁, hj₁⟩ := hcon
      have hj₁M : j₁ ≤ M := by
        by_contra h
        have h2 : ((e j₁ : ℚ) : ℝ) = 0 := he.1 j₁ (by omega)
        exact hj₁ (by exact_mod_cast h2)
      have hEe := hirr e ⟨j₁, hj₁M, hj₁⟩
      -- a common small step
      obtain ⟨t, ht, hstep⟩ : ∃ t : ℝ, 0 < t ∧ ∀ j ∈ range (M + 1), t * |(e j : ℝ)| ≤ |d j| := by
        have hj : ∀ j ∈ range (M + 1), ∃ t : ℝ, 0 < t ∧ t * |(e j : ℝ)| ≤ |d j| := fun j _ => by
          by_cases h2 : d j = 0
          · exact ⟨1, one_pos, by rw [hsupp j h2, h2]; simp⟩
          · have h3 := abs_pos.2 h2
            refine ⟨|d j| / (|(e j : ℝ)| + 1), by positivity, ?_⟩
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [abs_nonneg (e j : ℝ)]
        choose! τ hτ hτ' using hj
        have hne : (range (M + 1)).Nonempty := ⟨0, by simp⟩
        refine ⟨(range (M + 1)).inf' hne τ, (lt_inf'_iff hne).2 hτ, fun j hj => ?_⟩
        exact (mul_le_mul_of_nonneg_right (inf'_le τ hj) (abs_nonneg _)).trans (hτ' j hj)
      have hfeas : ∀ s : ℝ, |s| = t → (fun j => 1 * d j + s * (e j : ℝ)) ∈ feasible M A := by
        intro s hs
        refine ⟨ratSpace_comb hd.1 he 1 s, le_of_eq ?_⟩
        have habs : ∀ j ∈ range (M + 1), |1 * d j + s * (e j : ℝ)| =
            |d j| + s * (((sg (d j) : ℤ) : ℝ) * e j) := fun j hj => by
          have h2 := hstep j hj
          rw [← hs, ← abs_mul] at h2
          have h3 := abs_le.1 h2
          rcases lt_trichotomy (d j) 0 with h4 | h4 | h4
          · rw [abs_of_neg h4] at h3 ⊢
            rw [sg_neg h4, abs_of_nonpos (by linarith)]; push_cast; ring
          · rw [h4, hsupp j h4]; simp
          · rw [abs_of_pos h4] at h3 ⊢
            rw [sg_pos h4, abs_of_nonneg (by linarith)]; push_cast; ring
        rw [l1, sum_congr rfl habs, sum_add_distrib, ← mul_sum, hsgn, mul_zero, add_zero]
        exact hnorm
      have h2 := hmax' _ (hfeas t (abs_of_pos ht))
      have h3 := hmax' _ (hfeas (-t) (by rw [abs_neg, abs_of_pos ht]))
      rw [E_comb] at h2 h3
      have h4 : t * E M (fun j => (e j : ℝ)) f = 0 := by linarith
      exact hEe ((mul_eq_zero.1 h4).resolve_left ht.ne')
    -- rationality through `ℚ`-linear functionals vanishing at one
    intro j
    by_contra hcon
    push Not at hcon
    have hnot : d j ∉ Submodule.span ℚ {(1 : ℝ)} := fun h => by
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
      exact hcon q (by rw [← hq, Rat.smul_def, mul_one])
    obtain ⟨ψ, hψ, hψ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hψ1 : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : ℝ)}).map ψ :=
        ⟨1, Submodule.mem_span_singleton_self _, rfl⟩
      rw [hψ'] at this
      exact (Submodule.mem_bot ℚ).1 this
    refine hψ (hcomp (fun j => ψ (d j)) (ratSpace_apply hd.1 ψ) (fun j hj => by
      show ψ (d j) = 0; rw [hj, map_zero]) ?_ j)
    have h2 : ∑ j ∈ range (M + 1), ((sg (d j) : ℤ) : ℝ) * d j = 2 := by
      rw [← hnorm, l1]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy (d j) 0 with h4 | h4 | h4
      · rw [sg_neg h4, abs_of_neg h4]; simp
      · rw [h4]; simp
      · rw [sg_pos h4, abs_of_pos h4]; simp
    have h3 := congrArg ψ h2
    rw [map_sum, show (2 : ℝ) = (2 : ℚ) • (1 : ℝ) by rw [Rat.smul_def]; norm_num, map_smul, hψ1,
      smul_zero] at h3
    have h4 : ∀ j, ψ (((sg (d j) : ℤ) : ℝ) * d j) = ((sg (d j) : ℤ) : ℚ) * ψ (d j) :=
      fun j => by
        rw [show ((sg (d j) : ℤ) : ℝ) * d j = ((sg (d j) : ℤ) : ℚ) • d j by
          rw [Rat.smul_def]; push_cast; rfl, map_smul, smul_eq_mul]
    simp only [h4] at h3
    have h5 := congrArg (Rat.cast : ℚ → ℝ) h3
    push_cast at h5
    exact h5
  have huniq : ∀ e ∈ feasible M A, E M e f = E M d f → e = d := by
    intro e he heq
    have h2 := hrat d hd hmax'
    have h3 := hrat e he fun e' he' => heq ▸ hmax' e' he'
    choose x hx using h2
    choose y hy using h3
    by_contra hcon
    obtain ⟨j, hj⟩ : ∃ j, e j ≠ d j := by
      by_contra h; push Not at h; exact hcon (funext h)
    have hjM : j ≤ M := by
      by_contra h
      exact hj (by rw [he.1.1 j (by omega), hd.1.1 j (by omega)])
    refine hirr (fun j => y j - x j) ⟨j, hjM, fun h => hj ?_⟩ ?_
    · rw [hx, hy]; exact_mod_cast sub_eq_zero.1 h
    · have : (fun j => ((y j - x j : ℚ) : ℝ)) = fun j => 1 * e j + (-1) * d j := by
        funext j; rw [hx, hy]; push_cast; ring
      rw [this, E_comb, heq]; ring
  have hdrat := hrat d hd hmax'
  refine ⟨d, hd, by rw [hval d hd.1]; exact hpos,
    fun e he => by rw [hval d hd.1, hval e he.1]; exact hmax' e he,
    fun e he h => huniq e he (by rwa [hval d hd.1, hval e he.1] at h), hdrat, ?_, ?_⟩
  · rw [mem_extremePoints]
    refine ⟨hd, fun x hx y hy hxy => ?_⟩
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hxy
    have h2 : E M (s • x + t • y) f = s * E M x f + t * E M y f := E_comb f x y s t
    have h3 := hmax' x hx
    have h4 := hmax' y hy
    have h5 : E M x f = E M (s • x + t • y) f := le_antisymm h3 (by
      by_contra h
      have := mul_lt_mul_of_pos_left (not_le.1 h) hs
      have := mul_le_mul_of_nonneg_left h4 ht.le
      have h6 : s * E M (s • x + t • y) f + t * E M (s • x + t • y) f = E M (s • x + t • y) f := by
        rw [← add_mul, hst, one_mul]
      linarith)
    have h6 : E M y f = E M (s • x + t • y) f := le_antisymm h4 (by
      by_contra h
      have := mul_lt_mul_of_pos_left (not_le.1 h) ht
      have := mul_le_mul_of_nonneg_left h3 hs.le
      have h6 : s * E M (s • x + t • y) f + t * E M (s • x + t • y) f = E M (s • x + t • y) f := by
        rw [← add_mul, hst, one_mul]
      linarith)
    exact ⟨huniq x hx h5, huniq y hy h6⟩
  · choose x hx using hdrat
    have hfun : d = fun j => (x j : ℝ) := funext hx
    have hx0 : ∃ j ≤ M, x j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hpos.ne' (sum_eq_zero fun j hj => ?_)
      rw [hx, hcon j (by have := mem_range.1 hj; omega)]; simp
    have hs : ∑ j ∈ range (M + 1), x j = 0 := by
      have h2 := hd.1.2.1
      rw [sum_congr rfl fun j _ => hx j] at h2; exact_mod_cast h2
    rw [hfun]
    exact hp.derivative_generates hM hx0 hs

end CF.P33
