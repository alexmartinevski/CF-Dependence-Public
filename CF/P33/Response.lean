module

public import CF.P33.Envelope
public import CF.P33.Independence
public import CF.P33.Modulus
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas


@[expose] public section

/-! # P33 · Theorem 1.2: value and first derivatives -/

namespace CF.P33

open Finset Polynomial IntermediateField

variable {M : ℕ} {p : ℕ → ℝ} {u : ℝ}

/-- A nonzero rational vector is proportional to an integer vector with an odd entry. -/
theorem exists_odd_multiple {n : ℕ} {d : ℕ → ℚ} (hd : ∃ j ∈ range n, d j ≠ 0) :
    ∃ (c : ℚ) (δ : ℕ → ℤ), c ≠ 0 ∧ (∀ j ∈ range n, c * d j = δ j) ∧ ∃ j ∈ range n, ¬ (2 : ℤ) ∣ δ j := by
  classical
  have hex : ∃ N : ℕ, ∃ (c : ℚ) (δ : ℕ → ℤ), c ≠ 0 ∧ (∀ j ∈ range n, c * d j = δ j) ∧
      ∑ j ∈ range n, (δ j).natAbs = N := by
    refine ⟨_, ∏ i ∈ range n, ((d i).den : ℚ),
      fun j => (d j).num * ∏ i ∈ (range n).erase j, ((d i).den : ℤ), ?_, fun j hj => ?_, rfl⟩
    · exact prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (d i).den_ne_zero
    · rw [← mul_prod_erase _ _ hj]
      push_cast
      rw [← Rat.den_mul_eq_num (d j)]; ring
  obtain ⟨c, δ, hc, hδ, hN⟩ := Nat.find_spec hex
  refine ⟨c, δ, hc, hδ, ?_⟩
  by_contra hcon
  push Not at hcon
  choose! η hη using hcon
  obtain ⟨j, hj, hj'⟩ := hd
  have h1 : ∑ j ∈ range n, (δ j).natAbs = 2 * ∑ j ∈ range n, (η j).natAbs := by
    rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [hη j hj, Int.natAbs_mul]; rfl
  have h2 : 0 < ∑ j ∈ range n, (δ j).natAbs := sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨j, hj, Int.natAbs_pos.2 fun h0 => by
      have := hδ j hj; rw [h0, Int.cast_zero] at this
      exact (mul_ne_zero hc hj') this⟩
  refine Nat.find_min hex (m := ∑ j ∈ range n, (η j).natAbs) (by omega)
    ⟨c / 2, η, by positivity, fun j hj => ?_, rfl⟩
  have h3 := hδ j hj
  rw [hη j hj] at h3
  push_cast at h3
  linear_combination h3 / 2

/-- **No rational relation**: a nonzero rational combination of the `ℓ_j` is irrational. -/
theorem InClass.irrational (hM : 3 ≤ M) (hp : InClass M p) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hu : H M p u = D M p) {d : ℕ → ℚ} (hd : ∃ j ≤ M, d j ≠ 0) (q : ℚ) :
    E M (fun j => (d j : ℝ)) (ell M p u) ≠ q := by
  intro hq
  obtain ⟨z, rfl⟩ := hp
  set w := fun j => b M j + Lstep M * z j with hw
  have h : Cong M w := cong_class hM z
  obtain ⟨-, hroot⟩ := h.root_of_max hM h0 h1 hu
  obtain ⟨c, δ, hc, hδ, hodd⟩ := exists_odd_multiple (n := M + 1) (d := d) (by
    obtain ⟨j, hj, hj'⟩ := hd; exact ⟨j, mem_range.2 (by omega), hj'⟩)
  refine no_integral_relation hM z hw (δ := δ) (by
    obtain ⟨j, hj, hj'⟩ := hodd; exact ⟨j, by have := mem_range.1 hj; omega, hj'⟩) hroot
    ⟨((Sw w M : ℕ) : ℚ) ^ 2 * (c * q), ?_⟩
  have hS : ((Sw w M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.Sw_pos.ne'
  have hδE : c * E M (fun j => (d j : ℝ)) (ell M (pw w M) u) = E M (fun j => (δ j : ℝ)) (ell M (pw w M) u) := by
    rw [E, E, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h2 : (c : ℝ) * d j = δ j := by exact_mod_cast hδ j hj
    rw [← h2]; ring
  have hF : ∀ (v : ℕ → ℤ) (x : ℝ), aeval x ((Fz v M).map (Int.castRingHom ℚ)) =
      E M (fun j => (v j : ℝ)) fun j => x ^ j := fun v x => by
    simp only [Fz, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_sum,
      map_mul, map_pow, aeval_X, aeval_C, E]
    exact sum_congr rfl fun j _ => by simp
  have hFw : ∀ x : ℝ, E M (fun j => (((w j : ℕ) : ℤ) : ℝ)) (fun j => x ^ j) =
      (Sw w M : ℕ) * Fp M (pw w M) x := fun x => by
    rw [Fp, E, E, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : pw w M j = (w j : ℝ) / (Sw w M : ℕ) := rfl
    rw [this]; push_cast; field_simp
  push_cast
  rw [← hq, hδE]
  unfold ell
  rw [centred_sum]
  have hcomp : ((Fz δ M).comp (X ^ 2)).map (Int.castRingHom ℚ) =
      ((Fz δ M).map (Int.castRingHom ℚ)).comp (X ^ 2) := by
    rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
  simp only [obs, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    map_X, map_C, hcomp, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, aeval_comp, hF, hFw]
  simp only [Fp, eq_intCast, Int.cast_natCast, Int.cast_sum, map_natCast, map_intCast, map_sum,
    map_ofNat]
  push_cast
  ring

/-! ### The list of numbers -/

/-- The coordinate vector `e_j`. -/
def single (j i : ℕ) : ℝ := if i = j then 1 else 0

/-- The transfer of mass from index `0` to index `j`. -/
def transfer (j i : ℕ) : ℝ := single j i - single 0 i

/-- The `M + 2` numbers `1, D(p), ∂_{e₁-e₀} D(p), …, ∂_{e_M-e₀} D(p)`. -/
noncomputable def numbers (M : ℕ) (p : ℕ → ℝ) : Fin (M + 2) → ℝ :=
  Fin.cons 1 (Fin.cons (D M p) fun j : Fin M => dD M p (transfer (j + 1)))

theorem E_single {j : ℕ} (hj : j ≤ M) (f : ℕ → ℝ) : E M (single j) f = f j := by
  rw [E, sum_eq_single j]
  · simp [single]
  · intro i _ hi; simp [single, hi]
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem E_transfer {j : ℕ} (hj : j ≤ M) (f : ℕ → ℝ) : E M (transfer j) f = f j - f 0 := by
  rw [← E_single hj f, ← E_single (Nat.zero_le M) f, E, E, E, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [transfer]; ring

theorem sum_transfer {j : ℕ} (hj : j ≤ M) : ∑ i ∈ range (M + 1), transfer j i = 0 := by
  have := E_transfer (M := M) hj fun _ => 1
  simpa [E] using this

/-- **The derivative of the value** for a law of the class. -/
theorem InClass.dD_eq (hM : 3 ≤ M) (hp : InClass M p) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hu : H M p u = D M p) {d : ℕ → ℝ} (hd : ∑ j ∈ range (M + 1), d j = 0) :
    HasDerivAt (fun h : ℝ => D M fun j => p j + h * d j) (dD M p d) 0 ∧
      dD M p d = E M d (ell M p u) := by
  obtain ⟨v, -, hv⟩ := (hp.good hM).unique
  have h2 := hasDerivAt_D hd h0 h1 hu fun x hx0 hx1 hx => by
    rw [hv x ⟨⟨hx0, hx1⟩, hx⟩, hv u ⟨⟨h0, h1⟩, hu⟩]
  have h3 : dD M p d = E M d (ell M p u) := h2.deriv
  exact ⟨h3 ▸ h2, h3⟩

/-- **Theorem 1.2, independence.** -/
theorem InClass.linearIndependent (hM : 3 ≤ M) (hp : InClass M p) :
    LinearIndependent ℚ (numbers M p) := by
  obtain ⟨u, h0, h1, hu⟩ := exists_max M p
  have hg := hp.good hM
  choose! π hπ using hg.rational
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hc
  simp only [numbers, Fin.cons_zero, Fin.cons_succ, Rat.smul_def] at hc
  -- the combined coefficients of the centred powers
  set t : ℕ → ℚ := fun i => if h : i < M then c (Fin.succ (Fin.succ ⟨i, h⟩)) else 0 with ht
  have hti : ∀ i : Fin M, t i = c i.succ.succ := fun i => dif_pos i.2
  set δ : ℕ → ℚ := fun j => c 1 * π j + if j = 0 then -∑ i ∈ range M, t i else t (j - 1) with hδ
  have hval : D M p = E M p (ell M p u) := by rw [← hu, H_eq_ell hg.law]
  have hsum : ∑ i : Fin M, (c i.succ.succ : ℝ) * dD M p (transfer (i + 1)) =
      ∑ i ∈ range M, (t i : ℝ) * (ell M p u (i + 1) - ell M p u 0) := by
    rw [← Fin.sum_univ_eq_sum_range fun i => (t i : ℝ) * (ell M p u (i + 1) - ell M p u 0)]
    refine sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) + 1 ≤ M := i.2
    rw [(hp.dD_eq hM h0 h1 hu (sum_transfer hi)).2, E_transfer hi, hti]
  have hE : E M (fun j => (δ j : ℝ)) (ell M p u) = ((-c 0 : ℚ) : ℝ) := by
    have h2 : E M (fun j => (δ j : ℝ)) (ell M p u) = c 1 * E M p (ell M p u) +
        ∑ i ∈ range M, (t i : ℝ) * (ell M p u (i + 1) - ell M p u 0) := by
      rw [E, sum_range_succ', E, sum_range_succ' (fun j => p j * ell M p u j)]
      have h3 : ∀ j ∈ range M, (δ (j + 1) : ℝ) * ell M p u (j + 1) =
          c 1 * (p (j + 1) * ell M p u (j + 1)) + t j * ell M p u (j + 1) := fun j hj => by
        have := mem_range.1 hj
        rw [hπ (j + 1) (by omega), hδ]; simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        push_cast; ring
      rw [sum_congr rfl h3, sum_add_distrib, ← mul_sum, hπ 0 (by omega), hδ]
      simp only [if_true, mul_sub, sum_sub_distrib]
      push_cast
      rw [← sum_mul]; ring
    rw [h2, ← hval, ← hsum]
    push_cast
    have hc' : (c 0 : ℝ) * 1 + (c 1 * D M p +
      ∑ i : Fin M, (c i.succ.succ : ℝ) * dD M p (transfer (i + 1))) = 0 := hc
    linarith
  have hδ0 : ∀ j ≤ M, δ j = 0 := by
    by_contra hcon
    push Not at hcon
    exact hp.irrational hM h0 h1 hu hcon _ hE
  have hc1 : c 1 = 0 := by
    have h2 : ∑ j ∈ range (M + 1), δ j = 0 := sum_eq_zero fun j hj =>
      hδ0 j (by have := mem_range.1 hj; omega)
    have h3 : ∑ j ∈ range (M + 1), π j = 1 := by
      have h4 := hg.law.sum
      rw [sum_congr rfl fun j hj => hπ j (by have := mem_range.1 hj; omega)] at h4
      exact_mod_cast h4
    simp only [hδ] at h2
    rw [sum_add_distrib, ← mul_sum, h3, sum_range_succ' fun j => if j = 0 then _ else _] at h2
    simpa using h2
  have ht0 : ∀ i < M, t i = 0 := fun i hi => by
    have h2 := hδ0 (i + 1) (by omega)
    simp only [hδ, hc1] at h2
    simpa using h2
  have hc0 : c 0 = 0 := by
    have h2 : E M (fun j => (δ j : ℝ)) (ell M p u) = 0 := sum_eq_zero fun j hj => by
      show ((δ j : ℚ) : ℝ) * _ = 0
      rw [hδ0 j (by have := mem_range.1 hj; omega), Rat.cast_zero, zero_mul]
    rw [h2] at hE
    have : -c 0 = 0 := by exact_mod_cast hE.symm
    linarith
  intro i
  refine Fin.cases hc0 (fun i => Fin.cases hc1 (fun i => ?_) i) i
  rw [← hti]; exact ht0 i i.2

/-- **No proper intermediate field**: every irrational element of `ℚ(u)` generates it. -/
theorem InClass.generates (hM : 3 ≤ M) (hp : InClass M p) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hu : H M p u = D M p) {x : ℝ} (hx : x ∈ ℚ⟮u⟯) (hirr : ∀ q : ℚ, x ≠ q) : ℚ⟮x⟯ = ℚ⟮u⟯ := by
  obtain ⟨z, rfl⟩ := hp
  have h := cong_class hM z
  obtain ⟨-, hroot⟩ := h.root_of_max hM h0 h1 hu
  have halg : IsAlgebraic ℚ u := ⟨_, (h.irreducible' hM).ne_zero, hroot⟩
  have hx' : x ∈ ℚ⟮u⟯.toSubalgebra := hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic halg, Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨P, rfl⟩ := hx'
  rcases value_rational_or_generates (h.irreducible' hM) (h.preprimitive hM) hroot P with ⟨c, -, hc⟩ | h2
  · exact absurd hc (hirr c)
  · exact h2

theorem ell_mem (hp : ∀ j ≤ M, ∃ q : ℚ, p j = q) (u : ℝ) (j : ℕ) : ell M p u j ∈ ℚ⟮u⟯ := by
  have hu := mem_adjoin_simple_self ℚ u
  have hF : Fp M p u ∈ ℚ⟮u⟯ := by
    rw [Fp, E]
    refine sum_mem fun i hi => ?_
    obtain ⟨q, hq⟩ := hp i (by have := mem_range.1 hi; omega)
    rw [hq]; exact mul_mem (ℚ⟮u⟯.algebraMap_mem q) (pow_mem hu _)
  exact mul_mem (pow_mem hu _) (pow_mem (sub_mem (pow_mem hu _) hF) _)

theorem comb_mem (hp : ∀ j ≤ M, ∃ q : ℚ, p j = q) (u : ℝ) (d : ℕ → ℚ) :
    E M (fun j => (d j : ℝ)) (ell M p u) ∈ ℚ⟮u⟯ :=
  sum_mem fun j _ => mul_mem (ℚ⟮u⟯.algebraMap_mem (d j)) (ell_mem hp u j)

/-- **Theorem 1.2, generation.** Every nonzero rational redistribution of mass has a derivative
generating the field of the value. -/
theorem InClass.derivative_generates (hM : 3 ≤ M) (hp : InClass M p) {d : ℕ → ℚ}
    (hd : ∃ j ≤ M, d j ≠ 0) (hs : ∑ j ∈ range (M + 1), d j = 0) :
    ℚ⟮dD M p fun j => (d j : ℝ)⟯ = ℚ⟮D M p⟯ := by
  obtain ⟨u, h0, h1, hu⟩ := exists_max M p
  have hg := hp.good hM
  rw [(hg.fields u ⟨h0, h1⟩ hu).2, (hp.dD_eq hM h0 h1 hu (by exact_mod_cast hs)).2]
  exact hp.generates hM h0 h1 hu (comb_mem hg.rational u d) (hp.irrational hM h0 h1 hu hd)

/-- All numbers of the list lie in the field of the value. -/
theorem InClass.numbers_mem (hM : 3 ≤ M) (hp : InClass M p) (i : Fin (M + 2)) :
    numbers M p i ∈ ℚ⟮D M p⟯ := by
  obtain ⟨u, h0, h1, hu⟩ := exists_max M p
  have hg := hp.good hM
  refine Fin.cases (one_mem _) (fun i => Fin.cases (mem_adjoin_simple_self ℚ _) (fun j => ?_) i) i
  have hj : (j : ℕ) + 1 ≤ M := j.2
  simp only [numbers, Fin.cons_succ]
  rw [(hg.fields u ⟨h0, h1⟩ hu).2, (hp.dD_eq hM h0 h1 hu (sum_transfer hj)).2, E_transfer hj]
  exact sub_mem (ell_mem hg.rational u _) (ell_mem hg.rational u _)

/-- For `M = 3` the list is a basis: it spans the quintic field. -/
theorem InClass.basis_three (hp : InClass 3 p) :
    Submodule.span ℚ (Set.range (numbers 3 p)) = Subalgebra.toSubmodule ℚ⟮D 3 p⟯.toSubalgebra := by
  have hg := hp.good le_rfl
  haveI : FiniteDimensional ℚ ℚ⟮D 3 p⟯ := Module.finite_of_finrank_pos (by rw [hg.degree]; norm_num)
  haveI : FiniteDimensional ℚ (Subalgebra.toSubmodule ℚ⟮D 3 p⟯.toSubalgebra) :=
    inferInstanceAs (FiniteDimensional ℚ ℚ⟮D 3 p⟯)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact hp.numbers_mem le_rfl i
  · rw [finrank_span_eq_card (hp.linearIndependent le_rfl), Fintype.card_fin]
    exact hg.degree.symm

/-- **Corollary 6.2, ratios.** The ratio of two rational combinations of the list with independent
coefficient vectors generates the field. -/
theorem InClass.ratio_generates (hM : 3 ≤ M) (hp : InClass M p) {a c : Fin (M + 2) → ℚ}
    (h : LinearIndependent ℚ ![a, c]) :
    ℚ⟮(∑ i, (a i : ℝ) * numbers M p i) / ∑ i, (c i : ℝ) * numbers M p i⟯ = ℚ⟮D M p⟯ := by
  obtain ⟨u, h0, h1, hu⟩ := exists_max M p
  have hg := hp.good hM
  have hli := Fintype.linearIndependent_iff.1 (hp.linearIndependent hM)
  rw [LinearIndependent.pair_iff] at h
  have hmem : ∀ v : Fin (M + 2) → ℚ, ∑ i, (v i : ℝ) * numbers M p i ∈ ℚ⟮D M p⟯ := fun v =>
    sum_mem fun i _ => mul_mem (ℚ⟮D M p⟯.algebraMap_mem (v i)) (hp.numbers_mem hM i)
  have hne : ∑ i, (c i : ℝ) * numbers M p i ≠ 0 := fun h2 => by
    have h3 : ∀ i, c i = 0 := hli c (by simpa only [Rat.smul_def] using h2)
    have := h 0 1 (by ext i; simp [h3 i])
    exact one_ne_zero this.2
  have hdiv := div_mem (hmem a) (hmem c)
  rw [(hg.fields u ⟨h0, h1⟩ hu).2] at hdiv ⊢
  refine hp.generates hM h0 h1 hu hdiv fun q hq => ?_
  rw [div_eq_iff hne] at hq
  have h3 : ∀ i, a i - q * c i = 0 := hli (fun i => a i - q * c i) (by
    simp only [Rat.smul_def]
    push_cast
    simp only [sub_mul, sum_sub_distrib, hq, mul_sum, mul_assoc, sub_self])
  have := h 1 (-q) (by ext i; have := h3 i; simp; linarith)
  exact one_ne_zero this.1

end CF.P33
