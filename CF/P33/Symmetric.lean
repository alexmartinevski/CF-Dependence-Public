module

public import CF.P33.InertiaQ
public import CF.P33.Local
public import CF.P33.Perm
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.PolynomialGaloisGroup


@[expose] public section

/-! # P33 · The full symmetric group from the primes two and three

An irreducible integer polynomial with the reductions prescribed in the paper has the full
symmetric group on its roots. -/

namespace CF.P33

open Polynomial NumberField IsDedekindDomain Equiv

/-- The local data of the paper: `f` has degree `m + k`, is `X ^ m` modulo `2`, and its Newton
polygon at `2` has a second side of length `k` and odd height. For `k = 4` the reduction modulo `3`
is `X ^ n R` with `R` separable, `n` even and prime to `3`. -/
structure LocalData (f : ℤ[X]) (m k : ℕ) : Prop where
  odd : Odd m
  deg : f.natDegree = m + k
  two : f.map (Int.castRingHom (ZMod 2)) = X ^ m
  two0 : ∃ c, f.coeff 0 = 2 * c ∧ ¬ (2 : ℤ) ∣ c
  lead : (k = 4 ∧ ∃ c, f.leadingCoeff = 2 * c ∧ ¬ (2 : ℤ) ∣ c) ∨
      (k = 2 ∧ ∃ e c, 1 ≤ e ∧ f.leadingCoeff = 2 ^ (2 * e - 1) * c ∧ ¬ (2 : ℤ) ∣ c ∧
        (2 : ℤ) ^ e ∣ f.coeff (m + 1))
  three : k = 4 → ∃ (n : ℕ) (R : (ZMod 3)[X]), 0 < n ∧ Even n ∧ ¬ 3 ∣ n ∧
    (n = 2 ∨ 7 ≤ m) ∧ f.map (Int.castRingHom (ZMod 3)) = X ^ n * R ∧ R.Separable ∧ R.eval 0 ≠ 0 ∧
    m + k ≤ n + R.natDegree + 1 ∧ ∃ c, f.coeff 0 = 3 * c ∧ ¬ (3 : ℤ) ∣ c

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_place (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ∃ w : HeightOneSpectrum (𝓞 L), (ℓ : 𝓞 L) ∈ w.asIdeal := by
  have hℓ0 : (ℓ : 𝓞 L) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
  set p : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  have hpP : p.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hℓ.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hℓ.out)
  have hp0 : p ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.out.ne_zero
  have hpm : p.IsMaximal := hpP.isMaximal hp0
  have hker : RingHom.ker (algebraMap ℤ (𝓞 L)) ≤ p := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ (𝓞 L)).injective_int]; exact bot_le
  obtain ⟨Q, hQm, hQp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral p hker
  have hℓQ : (ℓ : 𝓞 L) ∈ Q := by
    have : (ℓ : ℤ) ∈ Q.under ℤ := by rw [hQp]; exact Ideal.mem_span_singleton_self _
    simpa using this
  exact ⟨⟨Q, hQm.isPrime, fun h => hℓ0 (by rw [h] at hℓQ; exact hℓQ)⟩, hℓQ⟩

/-- **Proposition 3.1, the group.** Every permutation of the roots is a Galois automorphism. -/
theorem symmetric_of_local {f : ℤ[X]} {m k : ℕ} (H : LocalData f m k)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hs : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits) :
    ∀ π : Perm ((f.map (Int.castRingHom ℚ)).rootSet L), ∃ σ : Gal(L/ℚ), ∀ x : (f.map (Int.castRingHom ℚ)).rootSet L, σ (x : L) = π x := by
  classical
  set F := f.map (Int.castRingHom ℚ)
  set X' := F.rootSet L
  have hf0 : f ≠ 0 := by rintro rfl; exact hirr.ne_zero (by simp [F])
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hFdeg : F.natDegree = m + k := by rw [natDegree_map_eq_of_injective hinj, H.deg]
  have hcardX : Fintype.card X' = m + k := by
    rw [card_rootSet_eq_natDegree hirr.separable hs, hFdeg]
  set S : Finset L := X'.toFinset
  have hSc : S.card = m + k := by rw [Set.toFinset_card, hcardX]
  have hSst : ∀ (σ : Gal(L/ℚ)), ∀ x ∈ S, σ • x ∈ S := fun σ x hx => by
    rw [Set.mem_toFinset] at hx ⊢; exact smul_mem_rootSet σ hx
  have hprod : f.map (Int.castRingHom L) = C (f.leadingCoeff : L) * ∏ α ∈ S, (X - C α) := by
    have h1 := hs.eq_prod_roots
    have h2 : (F.map (algebraMap ℚ L)).roots = S.val := by
      have h4 : S = (F.map (algebraMap ℚ L)).roots.toFinset := by
        ext x; simp [S, X', rootSet, aroots]
      rw [h4, Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots hirr.separable.map)]
    have h3 : F.map (algebraMap ℚ L) = f.map (Int.castRingHom L) := by
      rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
    have h4 : (f.map (Int.castRingHom L)).leadingCoeff = (f.leadingCoeff : L) := by
      rw [leadingCoeff_map_of_injective Int.cast_injective]; rfl
    rw [h2, h3, h4] at h1
    exact h1
  let ρ : Gal(L/ℚ) →* Perm X' := MulAction.toPermHom _ _
  have hρ : ∀ σ (x : X'), ((ρ σ x : X') : L) = σ (x : L) := fun σ x => rfl
  have htrans : ∀ a b : X', ∃ σ : Gal(L/ℚ), σ • a = b := fun a b => by
    have ha : aeval (a : L) F = 0 := aeval_eq_zero_of_mem_rootSet a.2
    have hb : aeval (b : L) F = 0 := aeval_eq_zero_of_mem_rootSet b.2
    have h1 := minpoly.eq_of_irreducible hirr ha
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (y := (a : L)) (x := (b : L))
      (Algebra.IsAlgebraic.isAlgebraic _) (by rw [← h1, map_mul, hb, zero_mul])
    exact ⟨σ, Subtype.ext hσ⟩
  -- the orbits at two
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨w, hw⟩ := exists_place (L := L) 2
  obtain ⟨U, hUS, hUc, hUst, hU1, hU2, ω, hω1, u, hu, hω2⟩ :=
    pattern_two (inert w 2 hw) f S (fun σ x hx => hSst σ x hx) hprod H.odd H.two hSc H.two0 H.lead
  have hmem : ∀ x : X', (x : L) ∈ S := fun x => Set.mem_toFinset.2 x.2
  let U' : Finset X' := Finset.univ.filter fun x => (x : L) ∈ U
  have hU'c : U'.card = k := by
    rw [← hUc]
    refine Finset.card_bij (fun x _ => (x : L)) (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, Set.mem_toFinset.1 (hUS hy)⟩, by
        simpa [U'] using hy, rfl⟩)
  have hk : 2 ≤ k ∧ Even k ∧ k ≤ 4 := by
    rcases H.lead with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have h2t := two_transitive htrans (inertiaGroup w) U'
    (Finset.card_pos.1 (by omega))
    (fun σ hσ a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hUst ⟨σ, hσ⟩ _ (Finset.mem_filter.1 ha).2⟩)
    (fun a ha b hb => by
      obtain ⟨σ, hσ⟩ := hU1 _ (Finset.mem_filter.1 ha).2 _ (Finset.mem_filter.1 hb).2
      exact ⟨σ, σ.2, Subtype.ext hσ⟩)
    (fun a ha b hb => by
      have h1 : ∀ c : X', c ∉ U' → (c : L) ∈ S \ U := fun c hc =>
        Finset.mem_sdiff.2 ⟨hmem c, fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
      obtain ⟨σ, hσ⟩ := hU2 _ (h1 a ha) _ (h1 b hb)
      exact ⟨σ, σ.2, Subtype.ext hσ⟩)
    (by
      rw [Finset.card_compl, hcardX, hU'c, Nat.add_sub_cancel]
      refine Nat.Coprime.symm ?_
      have : Nat.Coprime m (2 ^ 2) := (Nat.coprime_two_right.2 H.odd).pow_right 2
      rcases H.lead with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact this
      · exact Nat.coprime_two_right.2 H.odd)
  have hsupp : (ρ ω).support ⊆ U' := fun x hx => by
    by_contra hxU
    exact Perm.mem_support.1 hx (Subtype.ext (hω1 x (Finset.mem_sdiff.2 ⟨hmem x, fun h =>
      hxU (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩)))
  have hωne : ρ ω ≠ 1 := fun h => hω2 (by
    have := DFunLike.congr_fun h ⟨u, Set.mem_toFinset.1 (hUS hu)⟩
    exact congrArg Subtype.val this)
  have hsc : (ρ ω).support.card ≤ k := hU'c ▸ Finset.card_le_card hsupp
  have htop : ρ.range = ⊤ := by
    refine eq_top ρ.range (fun a b c d hab hcd => ?_) ?_
    · obtain ⟨σ, h1, h2⟩ := h2t a b c d hab hcd
      exact ⟨⟨ρ σ, σ, rfl⟩, h1, h2⟩
    · by_cases hk2 : k = 2
      · refine Or.inl ⟨ρ ω, ⟨ω, rfl⟩, Perm.card_support_eq_two.1 (le_antisymm (hk2 ▸ hsc) ?_)⟩
        exact Perm.two_le_card_support_of_ne_one hωne
      have hk4 : k = 4 := by rcases H.lead with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      obtain ⟨n, R, hn, hneven, h3n, hcase, hmod, hsep, hR0, hdeg, hc0⟩ := H.three hk4
      obtain ⟨w3, hw3⟩ := exists_place (L := L) 3
      obtain ⟨W, hWS, hWc, σ, hσ1, hσ2⟩ := pattern_tame (inert w3 3 hw3) f S
        (fun σ x hx => hSst σ x hx) hprod hn h3n hmod hsep hR0 (by omega) hc0
      let W' : Finset X' := Finset.univ.filter fun x => (x : L) ∈ W
      have hW'c : W'.card = n := by
        rw [← hWc]
        refine Finset.card_bij (fun x _ => (x : L)) (fun x hx => (Finset.mem_filter.1 hx).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, Set.mem_toFinset.1 (hWS hy)⟩, by
            simpa [W'] using hy, rfl⟩)
      have hn2 : 2 ≤ n := by obtain ⟨r, hr⟩ := hneven; omega
      have hpow : ∀ (i : ℤ) (x : X'), (((ρ σ) ^ i) x : L) = σ ^ i • (x : L) := fun i x => by
        rw [← map_zpow]; rfl
      have hsub : ∀ x : X', ρ σ x ≠ x → x ∈ W' := fun x hx => by
        by_contra hxW
        exact hx (Subtype.ext (hσ2 x (Finset.mem_sdiff.2 ⟨hmem x, fun h =>
          hxW (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩)))
      have hsame : ∀ x ∈ W', ∀ y ∈ W', (ρ σ).SameCycle x y := fun x hx y hy => by
        obtain ⟨i, hi⟩ := hσ1 _ (Finset.mem_filter.1 hx).2 _ (Finset.mem_filter.1 hy).2
        exact ⟨i, Subtype.ext ((hpow i x).trans hi)⟩
      have hmov : ∀ x ∈ W', ρ σ x ≠ x := fun x hx h => by
        obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (s := W') (by omega) x
        obtain ⟨i, hi⟩ := hsame x hx y hy
        rw [Perm.zpow_apply_eq_self_of_apply_eq_self h] at hi
        exact hxy hi.symm
      have hsuppW : (ρ σ).support = W' := Finset.ext fun x =>
        ⟨fun h => hsub x (Perm.mem_support.1 h), fun h => Perm.mem_support.2 (hmov x h)⟩
      have hcyc : (ρ σ).IsCycle := by
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < W'.card by omega)
        exact ⟨x, hmov x hx, fun y hy => hsame x hx y (hsub y hy)⟩
      rcases hcase with rfl | hm7
      · exact Or.inl ⟨ρ σ, ⟨σ, rfl⟩, Perm.card_support_eq_two.1 (by rw [hsuppW, hW'c])⟩
      · refine Or.inr ⟨⟨ρ ω, ⟨ω, rfl⟩, hωne, hk4 ▸ hsc⟩, by omega, ρ σ, ⟨σ, rfl⟩, ?_⟩
        rw [hcyc.sign, hsuppW, hW'c, hneven.neg_one_pow]
  intro π
  obtain ⟨σ, hσ⟩ := (htop ▸ Subgroup.mem_top π : π ∈ ρ.range)
  exact ⟨σ, fun x => by rw [← hσ]; rfl⟩

end CF.P33
