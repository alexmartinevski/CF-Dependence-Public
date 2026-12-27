module

public import CF.P33.Source
public import CF.P33.Model
public import CF.P33.Denominator
public import CF.P33.Field
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic


@[expose] public section

/-! # P33 · Theorem 1.1: prescribed degree -/

namespace CF.P33

open Finset Polynomial IntermediateField

variable {M : ℕ} {w : ℕ → ℕ}

/-- The critical factor over the rationals. -/
noncomputable def gQ (w : ℕ → ℕ) (M : ℕ) : ℚ[X] := (gN w M).map (Int.castRingHom ℚ)

/-- The profile as a rational polynomial. -/
noncomputable def hQ (w : ℕ → ℕ) (M : ℕ) : ℚ[X] :=
  C (((Sw w M : ℕ) : ℚ)⁻¹ ^ 2) * (Hz (fun j => (w j : ℚ)) M)

/-- **Proposition 3.1**: irreducibility and the full symmetric group. -/
theorem Cong.irreducible' (hM : 3 ≤ M) (h : Cong M w) : Irreducible (gQ w M) := h.irreducible hM

theorem Cong.fullSym (hM : 3 ≤ M) (h : Cong M w) : FullSym (gQ w M) := by
  haveI : NumberField (gQ w M).SplittingField :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
      to_finiteDimensional := inferInstance }
  haveI : IsGalois ℚ (gQ w M).SplittingField :=
    IsGalois.of_separable_splitting_field (h.irreducible' hM).separable
  exact symmetric_of_local (h.localData hM) (h.irreducible hM) (SplittingField.splits (gQ w M))

theorem Cong.gQ_natDegree (hM : 3 ≤ M) (h : Cong M w) : (gQ w M).natDegree = 2 * M - 1 := by
  rw [gQ, natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, h.natDegree hM]

theorem Cong.preprimitive (hM : 3 ≤ M) (h : Cong M w) :
    MulAction.IsPreprimitive (gQ w M).Gal ((gQ w M).rootSet (gQ w M).SplittingField) :=
  (h.fullSym hM).preprimitive

theorem Cong.Sw_pos (h : Cong M w) : 0 < Sw w M :=
  sum_pos (fun j hj => h.pos j (by have := mem_range.1 hj; omega)) (by simp)

/-- The laws of the class are strictly positive probability vectors. -/
theorem Cong.law (h : Cong M w) : Law M (pw w M) ∧ ∀ j ≤ M, 0 < pw w M j := by
  have hS : (0 : ℝ) < (Sw w M : ℕ) := by exact_mod_cast h.Sw_pos
  have hpos : ∀ j ≤ M, 0 < pw w M j := fun j hj =>
    div_pos (by exact_mod_cast h.pos j hj) hS
  refine ⟨⟨fun j hj => (hpos j hj).le, ?_⟩, hpos⟩
  have : ∑ j ∈ range (M + 1), pw w M j = ((Sw w M : ℕ) : ℝ) / ((Sw w M : ℕ) : ℝ) := by
    simp only [pw]
    rw [← sum_div, Sw]; push_cast; rfl
  rw [this, div_self hS.ne']

theorem Cong.nonconst (hM : 3 ≤ M) (h : Cong M w) : Nonconst M (pw w M) :=
  ⟨0, 1, by norm_num, by omega, h.law.2 0 (by omega), h.law.2 1 (by omega)⟩

theorem aeval_hQ (h : Cong M w) (u : ℝ) : aeval u (hQ w M) = H M (pw w M) u := by
  have hS : ((Sw w M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.Sw_pos.ne'
  have hF : ∀ v : ℝ, aeval v (Fz (fun j => (w j : ℚ)) M) = (Sw w M : ℕ) * Fp M (pw w M) v := by
    intro v
    rw [Fz, map_sum, Fp, E, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : pw w M j = (w j : ℝ) / (Sw w M : ℕ) := rfl
    rw [map_mul, aeval_C, map_pow, aeval_X, this, map_natCast]; field_simp
  have hsum : (∑ j ∈ range (M + 1), (w j : ℚ)) = ((Sw w M : ℕ) : ℚ) := by rw [Sw]; push_cast; rfl
  rw [hQ, Hz, hsum]
  simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X, aeval_comp, hF, map_natCast, map_inv₀]
  rw [H]; field_simp

theorem natDegree_Hz_le {R : Type*} [CommRing R] (w : ℕ → R) (M : ℕ) :
    (Hz w M).natDegree ≤ 2 * M + 2 := by
  rw [Hz_eq_pairs]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hj := mem_range.1 hj
  have hi := mem_range.1 hi
  rw [← C_mul]
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  have : ((X : R[X]) ^ (i + 1) - X ^ (j + 1)).natDegree ≤ M + 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_X_pow_le _).trans (by omega))
      ((natDegree_X_pow_le _).trans (by omega)))
  omega

theorem gQ_two (h : Cong M w) : C 2 * gQ w M = G (fun j => (w j : ℚ)) M := by
  have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) h.two_mul
  rw [Polynomial.map_mul, map_C, G_map] at h1
  simpa [gQ] using h1

/-- The derivative of the profile. -/
theorem derivative_hQ (h : Cong M w) : derivative (hQ w M) =
    C (((Sw w M : ℕ) : ℚ)⁻¹ ^ 2) * (4 * X * (X - 1)) * gQ w M := by
  rw [hQ, derivative_C_mul, derivative_Hz, ← gQ_two h]
  have : (C 2 : ℚ[X]) = 2 := map_ofNat C 2
  rw [this]; ring

theorem hQ_natDegree (hM : 3 ≤ M) (h : Cong M w) :
    0 < (hQ w M).natDegree ∧ (hQ w M).natDegree < 2 * (gQ w M).natDegree := by
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.1 h0
    have h1 := aeval_hQ h 0
    have h2 := aeval_hQ h (1 / 2)
    have h3 := H_pos h.law.1 (h.nonconst hM) (u := 1 / 2) (by norm_num) (by norm_num)
    rw [← hc, aeval_C] at h1 h2
    rw [H_zero] at h1
    rw [← h2, h1] at h3
    exact lt_irrefl _ h3
  · rw [h.gQ_natDegree hM]
    have : (hQ w M).natDegree ≤ 2 * M + 2 :=
      (natDegree_C_mul_le _ _).trans (natDegree_Hz_le (fun j => (w j : ℚ)) M)
    omega

theorem gQ_dvd (h : Cong M w) : gQ w M ∣ derivative (hQ w M) :=
  ⟨_, by rw [derivative_hQ h, mul_comm]⟩

/-- Every maximizer is a root of the critical factor. -/
theorem Cong.root_of_max (hM : 3 ≤ M) (h : Cong M w) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hu : H M (pw w M) u = D M (pw w M)) : (0 < u ∧ u < 1) ∧ aeval u (gQ w M) = 0 := by
  have hint := max_interior h.law.1 (h.nonconst hM) h0 h1 hu
  refine ⟨hint, ?_⟩
  have hloc : IsLocalMax (fun x => aeval x (hQ w M)) u := by
    filter_upwards [Ioo_mem_nhds hint.1 hint.2] with x hx
    rw [aeval_hQ h, aeval_hQ h, hu]
    exact H_le_D hx.1.le hx.2.le
  have hd := hloc.hasDerivAt_eq_zero ((hQ w M).hasDerivAt_aeval u)
  rw [derivative_hQ h] at hd
  simp only [map_mul, map_sub, aeval_C, aeval_X, map_one, map_ofNat] at hd
  rcases mul_eq_zero.1 hd with h2 | h2
  · exfalso
    have hS : ((Sw w M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.Sw_pos.ne'
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simp [hS] at h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith [hint.1]
      · linarith [hint.2]
  · exact h2

/-- The unique maximizer. -/
theorem Cong.unique_max (hM : 3 ≤ M) (h : Cong M w) :
    ∃! u : ℝ, u ∈ Set.Icc 0 1 ∧ H M (pw w M) u = D M (pw w M) := by
  obtain ⟨u, h0, h1, hu⟩ := exists_max M (pw w M)
  refine ⟨u, ⟨⟨h0, h1⟩, hu⟩, ?_⟩
  rintro v ⟨⟨h2, h3⟩, hv⟩
  obtain ⟨h4, h5⟩ := hQ_natDegree hM h
  exact values_injective (h.irreducible' hM) (h.preprimitive hM) h4 h5 (gQ_dvd h)
    (h.root_of_max hM h2 h3 hv).2 (h.root_of_max hM h0 h1 hu).2
    (by rw [aeval_hQ h, aeval_hQ h, hu, hv])

/-- The field properties of a law in the main theorem. -/
structure Good (M : ℕ) (p : ℕ → ℝ) : Prop where
  law : Law M p
  pos : ∀ j ≤ M, 0 < p j
  rational : ∀ j ≤ M, ∃ q : ℚ, p j = q
  unique : ∃! u : ℝ, u ∈ Set.Icc 0 1 ∧ H M p u = D M p
  fields : ∀ u : ℝ, u ∈ Set.Icc 0 1 → H M p u = D M p → (0 < u ∧ u < 1) ∧ ℚ⟮D M p⟯ = ℚ⟮u⟯
  degree : Module.finrank ℚ ℚ⟮D M p⟯ = 2 * M - 1
  galois : ∀ (L : Type) [Field L] [Algebra ℚ L] [IsNormalClosure ℚ ℚ⟮D M p⟯ L],
    Nonempty (Gal(L/ℚ) ≃* Equiv.Perm (Fin (2 * M - 1)))

theorem Cong.field_eq (hM : 3 ≤ M) (h : Cong M w) {u : ℝ} (hr : aeval u (gQ w M) = 0)
    (hu : H M (pw w M) u = D M (pw w M)) : ℚ⟮D M (pw w M)⟯ = ℚ⟮u⟯ := by
  obtain ⟨h4, h5⟩ := hQ_natDegree hM h
  rw [← hu, ← aeval_hQ h]
  exact retention (h.irreducible' hM) (h.preprimitive hM) h4 h5 (gQ_dvd h) hr

theorem Cong.finrank (hM : 3 ≤ M) (h : Cong M w) {u : ℝ} (hr : aeval u (gQ w M) = 0) :
    Module.finrank ℚ ℚ⟮u⟯ = 2 * M - 1 := by
  have hirr := h.irreducible' hM
  have hint : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.1 ⟨_, hirr.ne_zero, hr⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible hirr hr,
    natDegree_mul_C (by simpa using hirr.ne_zero), h.gQ_natDegree hM]

/-- **Theorem 1.1** for every law of the congruence class. -/
theorem Cong.good (hM : 3 ≤ M) (h : Cong M w) : Good M (pw w M) where
  law := h.law.1
  pos := h.law.2
  rational := fun j _ => ⟨(w j : ℚ) / (Sw w M : ℕ), by push_cast; rfl⟩
  unique := h.unique_max hM
  fields := fun u hu hu' => by
    obtain ⟨h1, h2⟩ := h.root_of_max hM hu.1 hu.2 hu'
    exact ⟨h1, h.field_eq hM h2 hu'⟩
  degree := by
    obtain ⟨u, h0, h1, hu⟩ := exists_max M (pw w M)
    obtain ⟨-, h2⟩ := h.root_of_max hM h0 h1 hu
    rw [h.field_eq hM h2 hu, h.finrank hM h2]
  galois := fun L _ _ hL => by
    obtain ⟨u, h0, h1, hu⟩ := exists_max M (pw w M)
    obtain ⟨-, h2⟩ := h.root_of_max hM h0 h1 hu
    rw [h.field_eq hM h2 hu] at hL
    have := (h.fullSym hM).normalClosure (h.irreducible' hM) h2 L
    rwa [h.gQ_natDegree hM] at this

/-- **Corollary 5.2.** Neither the maximizer nor the value is expressible by radicals. -/
theorem Cong.not_radical (hM : 3 ≤ M) (h : Cong M w) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hu : H M (pw w M) u = D M (pw w M)) :
    (u : ℂ) ∉ solvableByRad ℚ ℂ ∧ ((D M (pw w M) : ℝ) : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨-, h2⟩ := h.root_of_max hM h0 h1 hu
  have h3 : aeval (u : ℂ) (gQ w M) = 0 := by
    have := aeval_algebraMap_apply ℂ u (gQ w M)
    rw [h2, map_zero] at this
    exact this
  have h4 : (u : ℂ) ∉ solvableByRad ℚ ℂ :=
    (h.fullSym hM).not_radical (h.irreducible' hM) (by rw [h.gQ_natDegree hM]; omega) h3
  refine ⟨h4, fun h5 => h4 ?_⟩
  obtain ⟨h6, h7⟩ := hQ_natDegree hM h
  have h8 := retention (h.irreducible' hM) (h.preprimitive hM) h6 h7 (gQ_dvd h) h3
  have h9 : aeval (u : ℂ) (hQ w M) = ((D M (pw w M) : ℝ) : ℂ) := by
    have := aeval_algebraMap_apply ℂ u (hQ w M)
    rw [aeval_hQ h, hu] at this
    exact this
  rw [h9] at h8
  exact adjoin_simple_le_iff.2 h5 (h8 ▸ mem_adjoin_simple_self ℚ (u : ℂ))

/-! ### The least denominator -/

/-- The least common denominator over all laws with the properties of the theorem. -/
noncomputable def Hmin (M : ℕ) : ℕ := sInf (denom M '' {p | Good M p})

/-- A positive probability times the least common denominator is a positive integer. -/
theorem denom_mul_ge_one {p : ℕ → ℝ} (hpos : ∀ j ≤ M, 0 < p j)
    (hrat : ∀ j ≤ M, ∃ q : ℚ, p j = q) {j : ℕ} (hj : j ≤ M) : 1 ≤ (denom M p : ℝ) * p j := by
  choose! q hq using hrat
  have hmem : ∏ i ∈ range (M + 1), (q i).den ∈
      {h : ℕ | 0 < h ∧ ∀ j ≤ M, ∃ c : ℤ, (h : ℝ) * p j = c} := by
    refine ⟨prod_pos fun i _ => (q i).den_pos, fun j hj => ?_⟩
    rw [← mul_prod_erase _ _ (mem_range.2 (by omega : j < M + 1))]
    refine ⟨(q j).num * ∏ i ∈ (range (M + 1)).erase j, ((q i).den : ℤ), ?_⟩
    have h1 : ((q j).den : ℝ) * p j = (q j).num := by
      rw [hq j hj]; exact_mod_cast Rat.den_mul_eq_num (q j)
    push_cast
    rw [← h1]; ring
  obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨_, hmem⟩
  choose! c hc using h2
  have h4 := hc j hj
  have h5 : (0 : ℝ) < (denom M p : ℝ) * p j := mul_pos (by exact_mod_cast h1) (hpos j hj)
  change (denom M p : ℝ) * p j = c j at h4
  rw [h4] at h5 ⊢
  have : 0 < c j := by exact_mod_cast h5
  exact_mod_cast this

/-- `M + 1` positive probabilities need a common denominator at least `M + 1`. -/
theorem denom_ge_support {p : ℕ → ℝ} (hp : Law M p) (hpos : ∀ j ≤ M, 0 < p j)
    (hrat : ∀ j ≤ M, ∃ q : ℚ, p j = q) : M + 1 ≤ denom M p := by
  have h3 : ∀ j ∈ range (M + 1), (1 : ℝ) ≤ (denom M p : ℝ) * p j := fun j hj =>
    denom_mul_ge_one hpos hrat (by have := mem_range.1 hj; omega)
  have h4 := sum_le_sum h3
  rw [← mul_sum, hp.sum, mul_one, sum_const, card_range, nsmul_eq_mul, mul_one] at h4
  exact_mod_cast h4

/-- **Theorem 1.1.** The class laws have all field properties; the least denominator over all such
laws lies between `M + 1` and `S_b ≤ 10 M - 3`; within the class the least denominator is `S_b`,
attained only by the base law; `S_b = 10 M - 3` exactly for `M = 2 ^ (2 j + 1) - 1`, `j ≥ 1`. -/
theorem main_theorem (hM : 3 ≤ M) :
    (∀ z : ℕ → ℕ, Good M (pw (fun j => b M j + Lstep M * z j) M)) ∧
    M + 1 ≤ Hmin M ∧ Hmin M ≤ Sb M ∧
    IsLeast (Set.range fun z : ℕ → ℕ => denom M (pw (fun j => b M j + Lstep M * z j) M)) (Sb M) ∧
    (∀ z : ℕ → ℕ, denom M (pw (fun j => b M j + Lstep M * z j) M) = Sb M ↔
      ∀ j ≤ M, pw (fun j => b M j + Lstep M * z j) M j = pw (b M) M j) ∧
    Sb M ≤ 10 * M - 3 ∧
    (Sb M = 10 * M - 3 ↔ ∃ j, 1 ≤ j ∧ M = 2 ^ (2 * j + 1) - 1) := by
  have hbase : (fun j => b M j + Lstep M * (fun _ => 0) j) = b M := by funext j; simp
  have hgood : ∀ z : ℕ → ℕ, Good M (pw (fun j => b M j + Lstep M * z j) M) :=
    fun z => (cong_class hM z).good hM
  have hb : Good M (pw (b M) M) := by have := hgood fun _ => 0; rwa [hbase] at this
  refine ⟨hgood, ?_, ?_, ⟨⟨fun _ => 0, ?_⟩, ?_⟩, fun z => (denom_class hM z).2, Sb_le hM,
    Sb_eq_iff hM⟩
  · refine le_csInf ⟨_, _, hb, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact denom_ge_support hp.law hp.pos hp.rational
  · rw [← denom_base hM]
    exact Nat.sInf_le ⟨_, hb, rfl⟩
  · show denom M (pw (fun j => b M j + Lstep M * (fun _ => 0) j) M) = Sb M
    rw [hbase, denom_base hM]
  · rintro _ ⟨z, rfl⟩
    exact (denom_class hM z).1

end CF.P33
