module

public import CF.P33.Side


@[expose] public section

/-! # P33 · The two local orbit patterns

At `2` inertia has two orbits, `U` of size `k ∈ {2, 4}` and its complement of odd size `m`, and an
element trivial on the complement moves a root in `U`. At `3` a tame element acts as one cycle on
the roots of positive valuation and fixes the others. -/

namespace CF.P33

open Polynomial WithZero

variable {K I : Type*} [Field K] [DecidableEq K] [Group I] [Finite I] [MulSemiringAction I K]
  {v : Valuation K ℤᵐ⁰} {p : ℕ} [hp : Fact p.Prime]

theorem prod_max (S : Finset K) (v : Valuation K ℤᵐ⁰) [DecidablePred fun α => v α ≤ 1] :
    ∏ α ∈ S, max 1 (v α) = ∏ α ∈ S.filter fun α => ¬ v α ≤ 1, v α := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun α => v α ≤ 1),
    Finset.prod_eq_one fun α hα => max_eq_left (Finset.mem_filter.1 hα).2, one_mul]
  exact Finset.prod_congr rfl fun α hα => max_eq_right (not_le.1 (Finset.mem_filter.1 hα).2).le

/-- The constant coefficient has the valuation of the product of the small roots. -/
theorem v_coeff_zero (f : ℤ[X]) (a : K) (S : Finset K)
    (hprod : f.map (Int.castRingHom K) = C a * ∏ α ∈ S, (X - C α))
    (hg : v a * ∏ α ∈ S, max 1 (v α) = 1) [DecidablePred fun α => v α < 1] :
    v (f.coeff 0 : K) = ∏ α ∈ S.filter fun α => v α < 1, v α := by
  classical
  have h1 : (f.coeff 0 : K) = a * ∏ α ∈ S, (-α) := by
    have := congrArg (eval 0) hprod
    rw [← coeff_zero_eq_eval_zero, coeff_map, eval_mul, eval_prod] at this
    simpa using this
  have h2 : ∀ α, v (-α) = max 1 (v α) * min 1 (v α) := fun α => by
    rw [Valuation.map_neg]; rcases le_total (v α) 1 with h | h <;> simp [h]
  rw [h1, map_mul, map_prod, Finset.prod_congr rfl fun α _ => h2 α, Finset.prod_mul_distrib,
    ← mul_assoc, hg, one_mul, ← Finset.prod_filter_mul_prod_filter_not S (fun α => v α < 1),
    Finset.prod_congr rfl fun α hα => min_eq_right (Finset.mem_filter.1 hα).2.le]
  rw [Finset.prod_eq_one (s := S.filter fun α => ¬ v α < 1) fun α hα =>
    min_eq_left (not_lt.1 (Finset.mem_filter.1 hα).2), mul_one]

/-- Some element fixes a point of an odd orbit and moves a point of an even orbit. -/
theorem exists_fix_move {X : Type*} [MulAction I X] {x u : X}
    (hodd : Odd (MulAction.orbit I x).ncard) (heven : Even (MulAction.orbit I u).ncard) :
    ∃ ω : I, ω • x = x ∧ ω • u ≠ u := by
  by_contra hcon
  push Not at hcon
  have hle : MulAction.stabilizer I x ≤ MulAction.stabilizer I u := fun ω hω =>
    MulAction.mem_stabilizer_iff.2 (hcon ω (MulAction.mem_stabilizer_iff.1 hω))
  have h1 := Subgroup.index_dvd_of_le hle
  rw [MulAction.index_stabilizer, MulAction.index_stabilizer] at h1
  exact (Nat.not_even_iff_odd.2 hodd) (heven.trans_dvd h1)

/-- **The pattern at `2`.** -/
theorem pattern_two [Fact (Nat.Prime 2)] (H : Inert I v ((2 : ℕ) : K)) (f : ℤ[X]) (S : Finset K)
    (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S)
    (hprod : f.map (Int.castRingHom K) = C (f.leadingCoeff : K) * ∏ α ∈ S, (X - C α))
    {m k : ℕ} (hm : Odd m) (hf : f.map (Int.castRingHom (ZMod 2)) = X ^ m) (hcard : S.card = m + k)
    (h0 : ∃ c, f.coeff 0 = 2 * c ∧ ¬ (2 : ℤ) ∣ c)
    (hlc : (k = 4 ∧ ∃ c, f.leadingCoeff = 2 * c ∧ ¬ (2 : ℤ) ∣ c) ∨
      (k = 2 ∧ ∃ e c, 1 ≤ e ∧ f.leadingCoeff = 2 ^ (2 * e - 1) * c ∧ ¬ (2 : ℤ) ∣ c ∧
        (2 : ℤ) ^ e ∣ f.coeff (m + 1))) :
    ∃ U ⊆ S, U.card = k ∧ (∀ (σ : I), ∀ x ∈ U, σ • x ∈ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∃ σ : I, σ • x = y) ∧
      (∀ x ∈ S \ U, ∀ y ∈ S \ U, ∃ σ : I, σ • x = y) ∧
      ∃ ω : I, (∀ y ∈ S \ U, ω • y = y) ∧ ∃ u ∈ U, ω • u ≠ u := by
  classical
  have hv := H.lt
  have hf0 : f.map (Int.castRingHom (ZMod 2)) ≠ 0 := by rw [hf]; exact pow_ne_zero _ X_ne_zero
  obtain ⟨hg, hdeg, hord⟩ := gauss_split hv f _ S hprod hf0
  have hV := hord m 1 (by rw [hf, mul_one]) (by simp)
  rw [hf, natDegree_X_pow] at hdeg
  set V := S.filter fun α => v α < 1 with hVdef
  set V' := S.filter fun α => v α ≤ 1 with hV'def
  have hVV' : V = V' := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.le⟩)
    (by omega)
  set U := S.filter fun α => ¬ v α ≤ 1 with hUdef
  have hSU : S \ U = V := by
    rw [hVV']; ext x; simp only [U, V', Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hUc : U.card = k := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun α => v α ≤ 1)
    simp only [← hV'def, ← hUdef] at this; omega
  have hstV : ∀ (σ : I), ∀ x ∈ V, σ • x ∈ V := fun σ x hx => by
    rw [hVdef, Finset.mem_filter] at hx ⊢; exact ⟨hS σ x hx.1, by rw [H.inv]; exact hx.2⟩
  have hstU : ∀ (σ : I), ∀ x ∈ U, σ • x ∈ U := fun σ x hx => by
    rw [hUdef, Finset.mem_filter] at hx ⊢; exact ⟨hS σ x hx.1, by rw [H.inv]; exact hx.2⟩
  obtain ⟨c0, hc0, hc0'⟩ := h0
  have hc00 : v (f.coeff 0 : K) = v ((2 : ℕ) : K) := by
    have := v_int_pow (p := 2) (j := 1) hv (n := f.coeff 0) (u := c0) (by rw [hc0]; norm_num) hc0'
    rwa [pow_one] at this
  have hprodV : ∏ x ∈ V, v x = v ((2 : ℕ) : K) := by
    rw [← hc00, v_coeff_zero f _ S hprod hg]
  have hV0 : ∀ x ∈ V, x ≠ 0 := fun x hx h => by
    rw [Finset.prod_eq_zero hx (by rw [h, map_zero])] at hprodV
    exact H.v0 hprodV.symm
  obtain ⟨x0, hx0⟩ : V.Nonempty := Finset.card_pos.1 (by rw [hV]; exact hm.pos)
  have htrV := fun x hx => (H.eisenstein_orbit V hstV
    (fun x hx => (Finset.mem_filter.1 hx).2) hV0 hprodV (x := x) hx).1
  have hvV := (H.eisenstein_orbit V hstV
    (fun x hx => (Finset.mem_filter.1 hx).2) hV0 hprodV (x := x0) hx0).2
  have hg' : v (f.leadingCoeff : K) * ∏ α ∈ U, v α = 1 := by rw [prod_max] at hg; exact hg
  -- transitivity on `U`
  have hkeven : Even k := by rcases hlc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have htrU : ∀ x ∈ U, ∀ y ∈ U, ∃ σ : I, σ • x = y := by
    rcases hlc with ⟨rfl, c, hc, hc'⟩ | ⟨rfl, e, c, he, hc, hc', hdvd⟩
    · -- height one, applied to the inverses
      have hlc1 : v (f.leadingCoeff : K) = v ((2 : ℕ) : K) := by
        have := v_int_pow (p := 2) (j := 1) hv (n := f.leadingCoeff) (u := c)
          (by rw [hc]; norm_num) hc'
        rwa [pow_one] at this
      have hinj : Set.InjOn (fun x : K => x⁻¹) U := fun x _ y _ h => inv_injective h
      intro x hx y hy
      obtain ⟨σ, hσ⟩ := (H.eisenstein_orbit (U.image fun x => x⁻¹) (fun σ x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_image.2 ⟨σ • y, hstU σ y hy, (smul_inv'' σ y).symm⟩) (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          rw [map_inv₀]
          exact inv_lt_one_of_one_lt₀ (not_le.1 (Finset.mem_filter.1 hy).2)) (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          refine inv_ne_zero fun h => (Finset.mem_filter.1 hy).2 (by simp [h])) (by
          rw [Finset.prod_image hinj]
          simp only [map_inv₀, Finset.prod_inv_distrib]
          rw [← hlc1]; exact (eq_inv_of_mul_eq_one_left hg').symm)
          (Finset.mem_image_of_mem _ hx)).1 _ (Finset.mem_image_of_mem _ hy)
      exact ⟨σ, inv_injective (by rw [← hσ, smul_inv''])⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨x, hx, y, hy, hxy⟩ := hcon
      have hne : x ≠ y := fun h => hxy 1 (by rw [one_smul, h])
      have hUxy : U = {x, y} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩)
        (by rw [Finset.card_pair hne, hUc])).symm
      have hfx : ∀ σ : I, σ • x = x := fun σ => by
        have := hstU σ x hx
        rw [hUxy, Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_right (hxy σ)
      have hfy : ∀ σ : I, σ • y = y := fun σ => by
        have := hstU σ y hy
        rw [hUxy, Finset.mem_insert, Finset.mem_singleton] at this
        refine this.resolve_left fun h => hxy σ⁻¹ (by rw [← h, inv_smul_smul])
      have hv1 : ∀ z ∈ U, z ≠ 0 := fun z hz h => (Finset.mem_filter.1 hz).2 (by simp [h])
      obtain ⟨n1, hn1⟩ := H.fix x (hv1 x hx) hfx
      obtain ⟨n2, hn2⟩ := H.fix y (hv1 y hy) hfy
      have hlcv := v_int_pow (p := 2) (j := 2 * e - 1) hv (n := f.leadingCoeff) (u := c)
        (by rw [hc]; norm_num) hc'
      have hsum : ((2 * e - 1 : ℕ) : ℤ) + n1 + n2 = 0 := by
        rw [hUxy, Finset.prod_pair hne, hlcv, hn1, hn2, ← zpow_natCast, ← mul_assoc,
          ← zpow_add₀ H.v0, ← zpow_add₀ H.v0] at hg'
        exact H.zpow_inj (by rw [hg', zpow_zero])
      -- the next coefficient
      have hcoef : (f.coeff (m + 1) : K) = -(f.leadingCoeff : K) * ∑ α ∈ S, α := by
        have h1 := congrArg (fun P => P.coeff (m + 1)) hprod
        simp only [coeff_map, coeff_C_mul] at h1
        have h2 := Polynomial.prod_X_sub_C_coeff_card_pred S (fun α => α) (by omega)
        rw [hcard, show m + 2 - 1 = m + 1 by omega] at h2
        rw [h2] at h1
        simpa using h1
      wlog hlt : n1 < n2 generalizing x y n1 n2
      · refine this y hy x hx (fun σ h => hne ?_) hne.symm (by rw [hUxy, Finset.pair_comm]) hfy hfx
          n2 hn2 n1 hn1 (by omega) (by omega)
        rw [← h, hfy]
      have hbig : v (∑ α ∈ S, α) = v x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_of_mem_filter x hx)]
        refine Valuation.map_add_eq_of_lt_left _ ?_
        have hx1 : 1 < v x := not_le.1 (Finset.mem_filter.1 hx).2
        refine v.map_sum_lt (zero_lt_one.trans hx1).ne' fun z hz => ?_
        obtain ⟨hzx, hzS⟩ := Finset.mem_erase.1 hz
        by_cases hzU : z ∈ U
        · rw [hUxy, Finset.mem_insert, Finset.mem_singleton] at hzU
          rw [hzU.resolve_left hzx, hn1, hn2]
          exact zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 H.v0) H.lt hlt
        · refine lt_of_le_of_lt ?_ hx1
          by_contra hz1; exact hzU (Finset.mem_filter.2 ⟨hzS, hz1⟩)
      have h5 : v (f.coeff (m + 1) : K) = v ((2 : ℕ) : K) ^ (-n2) := by
        rw [hcoef, map_mul, Valuation.map_neg, hbig, hlcv, hn1, ← zpow_natCast,
          ← zpow_add₀ H.v0]
        congr 1; omega
      have h6 : v (f.coeff (m + 1) : K) ≤ v ((2 : ℕ) : K) ^ (e : ℤ) := by
        obtain ⟨d, hd⟩ := hdvd
        rw [hd]; push_cast
        rw [map_mul, map_pow, zpow_natCast]
        exact (mul_le_mul' le_rfl (v_int_le v d)).trans (mul_one _).le
      rw [h5] at h6
      have h7 := (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 H.v0) H.lt).1 h6
      omega
  refine ⟨U, Finset.filter_subset _ _, hUc, hstU, htrU, by rw [hSU]; exact htrV, ?_⟩
  -- an element fixing `x0` and moving a point of `U`
  obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.1 (by
    rw [hUc]; rcases hlc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num)
  have horb : ∀ (Z : Finset K), (∀ (σ : I), ∀ x ∈ Z, σ • x ∈ Z) →
      (∀ x ∈ Z, ∀ y ∈ Z, ∃ σ : I, σ • x = y) → ∀ z ∈ Z, (MulAction.orbit I z).ncard = Z.card :=
    fun Z h1 h2 z hz => by
      rw [← Set.ncard_coe_finset]; congr 1; ext y
      exact ⟨fun ⟨σ, hσ⟩ => hσ ▸ h1 σ z hz, fun hy => h2 z hz y hy⟩
  obtain ⟨ω, hω1, hω2⟩ := exists_fix_move (I := I) (x := x0) (u := u)
    (by rw [horb V hstV htrV x0 hx0, hV]; exact hm) (by rw [horb U hstU htrU u hu, hUc]; exact hkeven)
  refine ⟨ω, fun y hy => ?_, u, hu, hω2⟩
  rw [hSU] at hy
  have hmtame : v ((m : ℕ) : K) = 1 := by
    have := v_int_eq_one (p := 2) hv (n := (m : ℤ)) (by
      have := hm.not_two_dvd_nat; exact_mod_cast this)
    exact_mod_cast this
  rw [hV] at hvV
  refine H.fix_all V hstV hm.pos isCoprime_one_right hvV hV hmtame hx0 hy ?_
  rw [hω1, sub_self, map_zero]
  exact zero_lt_iff.2 ((v.ne_zero_iff).2 (hV0 x0 hx0))

/-- **The pattern at a tame prime.** A single element acts as one cycle on the `n` roots of
positive valuation and fixes the remaining roots. -/
theorem pattern_tame (H : Inert I v (p : K)) (f : ℤ[X]) (S : Finset K)
    (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S)
    (hprod : f.map (Int.castRingHom K) = C (f.leadingCoeff : K) * ∏ α ∈ S, (X - C α))
    {n : ℕ} {R : (ZMod p)[X]} (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hf : f.map (Int.castRingHom (ZMod p)) = X ^ n * R) (hR : R.Separable) (hR0 : R.eval 0 ≠ 0)
    (hcard : S.card ≤ n + R.natDegree + 1) (h0 : ∃ c, f.coeff 0 = p * c ∧ ¬ (p : ℤ) ∣ c) :
    ∃ W ⊆ S, W.card = n ∧ ∃ σ : I, (∀ x ∈ W, ∀ y ∈ W, ∃ i : ℤ, σ ^ i • x = y) ∧
      ∀ y ∈ S \ W, σ • y = y := by
  classical
  have hv := H.lt
  have hf0 : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [hf]; exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hR.ne_zero
  obtain ⟨hg, hdeg, hord⟩ := gauss_split hv f _ S hprod hf0
  have hWc := hord n R hf hR0
  rw [hf, natDegree_mul (pow_ne_zero _ X_ne_zero) hR.ne_zero, natDegree_X_pow] at hdeg
  set W := S.filter fun α => v α < 1 with hWdef
  have hstW : ∀ (σ : I), ∀ x ∈ W, σ • x ∈ W := fun σ x hx => by
    rw [hWdef, Finset.mem_filter] at hx ⊢; exact ⟨hS σ x hx.1, by rw [H.inv]; exact hx.2⟩
  obtain ⟨c0, hc0, hc0'⟩ := h0
  have hprodW : ∏ x ∈ W, v x = v (p : K) := by
    have := v_int_pow (p := p) (j := 1) hv (n := f.coeff 0) (u := c0) (by rw [hc0, pow_one]) hc0'
    rw [pow_one] at this
    rw [← this, v_coeff_zero f _ S hprod hg]
  have hW0 : ∀ x ∈ W, x ≠ 0 := fun x hx h => by
    rw [Finset.prod_eq_zero hx (by rw [h, map_zero])] at hprodW
    exact H.v0 hprodW.symm
  obtain ⟨x0, hx0⟩ : W.Nonempty := Finset.card_pos.1 (by omega)
  have htr := fun x hx => (H.eisenstein_orbit W hstW
    (fun x hx => (Finset.mem_filter.1 hx).2) hW0 hprodW (x := x) hx).1
  have hvW := (H.eisenstein_orbit W hstW
    (fun x hx => (Finset.mem_filter.1 hx).2) hW0 hprodW (x := x0) hx0).2
  rw [hWc] at hvW
  have hntame : v ((n : ℕ) : K) = 1 := by
    have := v_int_eq_one (p := p) hv (n := (n : ℤ)) (by exact_mod_cast hpn)
    exact_mod_cast this
  obtain ⟨σ, hσ⟩ := H.tame_cyclic W hstW hn isCoprime_one_right hvW hWc hntame
  refine ⟨W, Finset.filter_subset _ _, hWc, σ, fun x hx y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨τ, hτ⟩ := htr x hx y hy
    obtain ⟨i, hi⟩ := hσ τ
    exact ⟨i, by rw [← hi x hx, hτ]⟩
  · obtain ⟨hyS, hyW⟩ := Finset.mem_sdiff.1 hy
    have hy1 : ¬ v y < 1 := fun h => hyW (Finset.mem_filter.2 ⟨hyS, h⟩)
    by_cases hy2 : v y ≤ 1
    · have hy3 : v y = 1 := le_antisymm hy2 (not_lt.1 hy1)
      exact unram_fix hv f _ S hprod hf hR hyS (hS σ y hyS) hy3 (H.res σ y hy2)
    · -- at most one root lies outside the unit disc
      have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun α => v α ≤ 1)
      have h2 : (S.filter fun α => ¬ v α ≤ 1).card ≤ 1 := by omega
      refine Finset.card_le_one.1 h2 _ (Finset.mem_filter.2 ⟨hS σ y hyS, ?_⟩) _
        (Finset.mem_filter.2 ⟨hyS, hy2⟩)
      rw [H.inv]; exact hy2

end CF.P33
