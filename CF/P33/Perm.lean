module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating


@[expose] public section

/-! # P33 · From two local orbits to the symmetric group

A transitive group with a subgroup having exactly two orbits of coprime sizes is doubly
transitive. A nontrivial element supported on at most four points then gives a three-cycle as a
commutator with a conjugate, by counting translates. -/

namespace CF.P33

open Equiv MulAction

section Count

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] [DecidableEq X]

/-- In a transitive action the number of elements carrying `a` to `b` is the same for all pairs. -/
theorem card_transporter (Y : Finset X) (htr : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g : G, g • a = b)
    (hst : ∀ (g : G), ∀ a ∈ Y, g • a ∈ Y) {a b : X} (ha : a ∈ Y) (hb : b ∈ Y) :
    (Finset.univ.filter fun g : G => g • a = b).card * Y.card = Fintype.card G := by
  have h1 : ∀ c ∈ Y, (Finset.univ.filter fun g : G => g • a = c).card =
      (Finset.univ.filter fun g : G => g • a = b).card := fun c hc => by
    obtain ⟨t, ht⟩ := htr c hc b hb
    refine Finset.card_bij (fun g _ => t * g) ?_ ?_ ?_
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg, ht]
    · intro g _ g' _ h; exact mul_left_cancel h
    · intro g hg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨t⁻¹ * g, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_smul, hg, ← ht, inv_smul_smul]
  have h2 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G)) (t := Y)
    (f := fun g => g • a) (fun g _ => hst g a ha)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Finset.card_univ] at h2
  rw [h2, mul_comm]

/-- Some translate of `A` misses `B` if `|A| |B| < |Y|`. -/
theorem exists_disjoint_translate (Y : Finset X) (htr : ∀ a ∈ Y, ∀ b ∈ Y, ∃ g : G, g • a = b)
    (hst : ∀ (g : G), ∀ a ∈ Y, g • a ∈ Y) {A B : Finset X} (hA : A ⊆ Y) (hB : B ⊆ Y)
    (hlt : A.card * B.card < Y.card) : ∃ g : G, ∀ a ∈ A, g • a ∉ B := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.univ : Finset G) ⊆
      (A ×ˢ B).biUnion fun p => Finset.univ.filter fun g : G => g • p.1 = p.2 := fun g _ => by
    obtain ⟨a, ha, hb⟩ := hcon g
    exact Finset.mem_biUnion.2 ⟨(a, g • a), Finset.mem_product.2 ⟨ha, hb⟩, by simp⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 := Nat.mul_le_mul_right Y.card h2
  rw [Finset.sum_mul, Finset.sum_congr rfl fun p hp => card_transporter Y htr hst
    (hA (Finset.mem_product.1 hp).1) (hB (Finset.mem_product.1 hp).2), Finset.sum_const,
    Finset.card_product, smul_eq_mul, Finset.card_univ, mul_comm] at h3
  exact absurd (Nat.le_of_mul_le_mul_right h3 Fintype.card_pos) (by omega)

end Count

section TwoOrbits

variable {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X] [MulAction G X]

/-- **Double transitivity.** If a subgroup of a transitive group has the orbits `U` and `Uᶜ`, of
coprime sizes, the group is doubly transitive. -/
theorem two_transitive (htrans : ∀ a b : X, ∃ g : G, g • a = b) (H : Subgroup G) (U : Finset X)
    (hU : U.Nonempty) (hUs : ∀ h ∈ H, ∀ a ∈ U, h • a ∈ U)
    (h1 : ∀ a ∈ U, ∀ b ∈ U, ∃ h ∈ H, h • a = b) (h2 : ∀ a ∉ U, ∀ b ∉ U, ∃ h ∈ H, h • a = b)
    (hco : Nat.Coprime U.card Uᶜ.card) :
    ∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d := by
  classical
  haveI := Fintype.ofFinite G
  -- `H` is transitive on `U × Uᶜ`
  have hUV : ∀ a ∈ U, ∀ b ∉ U, ∀ c ∈ U, ∀ d ∉ U, ∃ h : G, h • a = c ∧ h • b = d := by
    intro a ha b hb c hc d hd
    have hUs' : ∀ h : H, ∀ x, x ∉ U → h • x ∉ U := fun h x hx hx' => hx (by
      have := hUs _ (H.inv_mem h.2) _ hx'
      rwa [show (h : G)⁻¹ • (h • x) = x from inv_smul_smul (h : G) x] at this)
    have key : ∀ O : Finset (X × X), O.Nonempty → (∀ p ∈ O, p.1 ∈ U ∧ p.2 ∉ U) →
        (∀ h : H, ∀ p ∈ O, h • p ∈ O) → O = U ×ˢ Uᶜ := by
      intro O hO hOs hOst
      refine Finset.eq_of_subset_of_card_le (fun p hp => Finset.mem_product.2
        ⟨(hOs p hp).1, Finset.mem_compl.2 (hOs p hp).2⟩) ?_
      rw [Finset.card_product]
      refine Nat.le_of_dvd hO.card_pos (hco.mul_dvd_of_dvd_of_dvd ?_ ?_)
      · -- fibres over `U` have equal size
        have hf : ∀ x ∈ U, ∀ y ∈ U, (O.filter fun p => p.1 = x).card =
            (O.filter fun p => p.1 = y).card := fun x hx y hy => by
          obtain ⟨h, hh, hxy⟩ := h1 x hx y hy
          refine Finset.card_bij (fun p _ => (⟨h, hh⟩ : H) • p) ?_
            (fun p _ q _ e => MulAction.injective _ e) ?_
          · intro p hp; rw [Finset.mem_filter] at hp ⊢
            exact ⟨hOst _ _ hp.1, by rw [← hxy, ← hp.2]; rfl⟩
          · intro p hp; rw [Finset.mem_filter] at hp
            refine ⟨(⟨h, hh⟩ : H)⁻¹ • p, ?_, smul_inv_smul _ _⟩
            rw [Finset.mem_filter]
            refine ⟨hOst _ _ hp.1, ?_⟩
            rw [Prod.smul_fst, hp.2, inv_smul_eq_iff]; exact hxy.symm
        have h3 := Finset.card_eq_sum_card_fiberwise (s := O) (t := U) (f := Prod.fst)
          (fun p hp => (hOs p hp).1)
        rw [Finset.sum_congr rfl fun x hx => hf x hx a ha, Finset.sum_const, smul_eq_mul] at h3
        exact ⟨_, h3⟩
      · have hf : ∀ x ∉ U, ∀ y ∉ U, (O.filter fun p => p.2 = x).card =
            (O.filter fun p => p.2 = y).card := fun x hx y hy => by
          obtain ⟨h, hh, hxy⟩ := h2 x hx y hy
          refine Finset.card_bij (fun p _ => (⟨h, hh⟩ : H) • p) ?_
            (fun p _ q _ e => MulAction.injective _ e) ?_
          · intro p hp; rw [Finset.mem_filter] at hp ⊢
            exact ⟨hOst _ _ hp.1, by rw [← hxy, ← hp.2]; rfl⟩
          · intro p hp; rw [Finset.mem_filter] at hp
            refine ⟨(⟨h, hh⟩ : H)⁻¹ • p, ?_, smul_inv_smul _ _⟩
            rw [Finset.mem_filter]
            refine ⟨hOst _ _ hp.1, ?_⟩
            rw [Prod.smul_snd, hp.2, inv_smul_eq_iff]; exact hxy.symm
        have h3 := Finset.card_eq_sum_card_fiberwise (s := O) (t := Uᶜ) (f := Prod.snd)
          (fun p hp => Finset.mem_coe.2 (Finset.mem_compl.2 (hOs p hp).2))
        rw [Finset.sum_congr rfl fun x hx => hf x (Finset.mem_compl.1 hx) b hb, Finset.sum_const,
          smul_eq_mul] at h3
        exact ⟨_, h3⟩
    have hO := key (Finset.univ.filter fun p : X × X => ∃ h : H, h • (a, b) = p)
      ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, one_smul _ _⟩⟩ (fun p hp => by
        obtain ⟨h, rfl⟩ := (Finset.mem_filter.1 hp).2
        exact ⟨hUs h h.2 a ha, hUs' h b hb⟩) (fun h p hp => by
        obtain ⟨h', rfl⟩ := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h * h', mul_smul _ _ _⟩)
    have hcd : (c, d) ∈ Finset.univ.filter fun p : X × X => ∃ h : H, h • (a, b) = p := by
      rw [hO]; exact Finset.mem_product.2 ⟨hc, Finset.mem_compl.2 hd⟩
    obtain ⟨h, hh⟩ := (Finset.mem_filter.1 hcd).2
    exact ⟨h, congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  -- translates of `U` separate points
  let T : X → Finset G := fun x => Finset.univ.filter fun g => g • x ∈ U
  have hT : ∀ (g : G) x, T (g • x) = (T x).map (Equiv.mulRight g⁻¹).toEmbedding := fun g x => by
    ext t
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [show (Equiv.mulRight g⁻¹).symm t = t * g by simp [Equiv.mulRight], mul_smul]
  have hTc : ∀ x y, (T x).card = (T y).card := fun x y => by
    obtain ⟨g, rfl⟩ := htrans x y
    rw [hT, Finset.card_map]
  let B : X → Finset X := fun x => Finset.univ.filter fun y => T y = T x
  have hBc : ∀ x y, (B x).card = (B y).card := fun x y => by
    obtain ⟨g, rfl⟩ := htrans x y
    refine Finset.card_bij (fun z _ => g • z) ?_ (fun p _ q _ e => MulAction.injective g e) ?_
    · intro z hz; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [hT, hT, hz]
    · intro z hz; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨g⁻¹ • z, ?_, smul_inv_smul _ _⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hT, hz, hT, Finset.map_map]
      ext t; simp
  obtain ⟨u, hu⟩ := hU
  have hdiv : ∀ Z : Finset X, (∀ x ∈ Z, B x ⊆ Z) → (B u).card ∣ Z.card := fun Z hZ => by
    have h3 := Finset.card_eq_sum_card_fiberwise (s := Z) (t := Z.image T) (f := T)
      (fun p hp => Finset.mem_coe.2 (Finset.mem_image_of_mem T hp))
    rw [h3]
    refine Finset.dvd_sum fun t ht => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    have : (Z.filter fun y => T y = T x) = B x := by
      ext y; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hZ x hx (by simpa [B] using h), h⟩⟩
    rw [this, hBc x u]
  have hTU : ∀ x y, T x = T y → (x ∈ U ↔ y ∈ U) := fun x y h => by
    have := Finset.ext_iff.1 h 1
    simpa [T] using this
  have hb1 : (B u).card = 1 := by
    have d1 := hdiv U fun x hx y hy => (hTU y x (Finset.mem_filter.1 hy).2).2 hx
    have d2 := hdiv Uᶜ fun x hx y hy => Finset.mem_compl.2 fun hyU =>
      Finset.mem_compl.1 hx ((hTU y x (Finset.mem_filter.1 hy).2).1 hyU)
    exact Nat.eq_one_of_dvd_coprimes hco d1 d2
  have hsep : ∀ x y, x ≠ y → ∃ g : G, g • x ∈ U ∧ g • y ∉ U := fun x y hxy => by
    by_contra hcon
    push Not at hcon
    have hsub : T x ⊆ T y := fun g hg => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact hcon g hg
    have heq := Finset.eq_of_subset_of_card_le hsub (hTc y x).le
    have hx : x ∈ B x := by simp [B]
    have hy : y ∈ B x := by simp [B, heq]
    exact hxy (Finset.card_le_one.1 ((hBc x u).trans hb1).le x hx y hy)
  intro a b c d hab hcd
  obtain ⟨g, hg1, hg2⟩ := hsep a b hab
  obtain ⟨g', hg1', hg2'⟩ := hsep c d hcd
  obtain ⟨h, hh1, hh2⟩ := hUV _ hg1 _ hg2 _ hg1' _ hg2'
  exact ⟨g'⁻¹ * h * g, by rw [mul_smul, mul_smul, hh1, inv_smul_smul],
    by rw [mul_smul, mul_smul, hh2, inv_smul_smul]⟩

end TwoOrbits

section Jordan

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The commutator of two permutations whose supports meet in one point is a three-cycle. -/
theorem commutator_three_cycle {τ ρ : Perm X} {x : X} (hτ : τ x ≠ x) (hρ : ρ x ≠ x)
    (h : ∀ y, y ≠ x → τ y = y ∨ ρ y = y) : (τ * ρ * τ⁻¹ * ρ⁻¹).IsThreeCycle := by
  have a1 : ∀ y, y ≠ x → τ y ≠ y → ρ y = y := fun y hy h' => (h y hy).resolve_left h'
  have a2 : ∀ y, y ≠ x → ρ y ≠ y → τ y = y := fun y hy h' => (h y hy).resolve_right h'
  have hτx : ρ (τ x) = τ x := a1 _ hτ fun e => hτ (τ.injective e)
  have hρx : τ (ρ x) = ρ x := a2 _ hρ fun e => hρ (ρ.injective e)
  have hne : τ x ≠ ρ x := fun e => hτ (τ.injective (by rw [e, hρx]))
  have heq : τ * ρ = swap x (ρ x) * swap x (τ x) * (ρ * τ) := by
    ext y
    simp only [Perm.mul_apply]
    by_cases hy : y = x
    · subst hy
      rw [hτx, hρx, swap_apply_right, swap_apply_left]
    by_cases hτy : τ y = y
    · rw [hτy]
      by_cases hρy : ρ y = y
      · rw [hρy, hτy, swap_apply_of_ne_of_ne hy (fun e => hτ (τ.injective (by rw [← e]; exact hτy))),
          swap_apply_of_ne_of_ne hy (fun e => hρ (ρ.injective (by rw [← e]; exact hρy)))]
      · by_cases hz : ρ y = x
        · rw [hz, swap_apply_left, swap_apply_of_ne_of_ne hτ hne]
        · rw [a2 _ hz fun e => hρy (ρ.injective e),
            swap_apply_of_ne_of_ne hz (fun e => hρy (ρ.injective (by rw [e]; exact hτx))),
            swap_apply_of_ne_of_ne hz (fun e => hy (ρ.injective e))]
    · rw [a1 y hy hτy]
      by_cases hz : τ y = x
      · rw [hz, swap_apply_of_ne_of_ne hρ hne.symm, swap_apply_right]
      · rw [a1 _ hz fun e => hτy (τ.injective e),
          swap_apply_of_ne_of_ne hz (fun e => hy (τ.injective e)),
          swap_apply_of_ne_of_ne hz (fun e => hτy (τ.injective (by rw [e]; exact hρx)))]
  rw [show τ * ρ * τ⁻¹ * ρ⁻¹ = τ * ρ * (ρ * τ)⁻¹ by group, heq, mul_inv_cancel_right]
  exact Perm.isThreeCycle_swap_mul_swap_same hρ.symm hτ.symm hne.symm

/-- **The permutation group of the paper.** A doubly transitive group is symmetric as soon as it
contains a transposition, or a nontrivial element supported on four of at least eleven points
together with an odd element. -/
theorem eq_top (Γ : Subgroup (Perm X))
    (h2 : ∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : Γ, g • a = c ∧ g • b = d)
    (h : (∃ τ ∈ Γ, τ.IsSwap) ∨ ((∃ τ ∈ Γ, τ ≠ 1 ∧ τ.support.card ≤ 4) ∧ 11 ≤ Fintype.card X ∧
      ∃ τ ∈ Γ, Perm.sign τ = -1)) : Γ = ⊤ := by
  classical
  have hprim : IsPreprimitive Γ X := by
    have : IsMultiplyPretransitive Γ X 2 := by
      rw [is_two_pretransitive_iff]
      intro a b c d hab hcd
      exact h2 a b c d hab hcd
    exact isPreprimitive_of_is_two_pretransitive this
  rcases h with ⟨τ, hτ, hs⟩ | ⟨⟨τ, hτ, hne, hc⟩, hX, ω, hω, hsign⟩
  · exact Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim τ hs hτ
  obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
    by_contra hcon; push Not at hcon; exact hne (Perm.ext hcon)
  -- a conjugate meeting the support in `x` only
  obtain ⟨σ, hσ⟩ := exists_disjoint_translate (G := stabilizer Γ x) (X := X)
    (Finset.univ.erase x) (A := τ.support.erase x) (B := τ.support.erase x)
    (fun a ha b hb => by
      obtain ⟨g, hg1, hg2⟩ := h2 x a x b (Finset.ne_of_mem_erase ha).symm
        (Finset.ne_of_mem_erase hb).symm
      exact ⟨⟨g, hg1⟩, hg2⟩)
    (fun g a ha => Finset.mem_erase.2 ⟨fun e => Finset.ne_of_mem_erase ha
      (MulAction.injective g (e.trans (mem_stabilizer_iff.1 g.2).symm)), Finset.mem_univ _⟩)
    (Finset.erase_subset_erase _ (Finset.subset_univ _))
    (Finset.erase_subset_erase _ (Finset.subset_univ _)) (by
      rw [Finset.card_erase_of_mem (Perm.mem_support.2 hx), Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ]
      have : τ.support.card - 1 ≤ 3 := by omega
      calc _ ≤ 3 * 3 := Nat.mul_le_mul this this
        _ < _ := by omega)
  set s : Perm X := ((σ : Γ) : Perm X)
  have hsx : s x = x := σ.2
  have hsx' : s⁻¹ x = x := by rw [Perm.inv_eq_iff_eq]; exact hsx.symm
  have hsΓ : s ∈ Γ := (σ : Γ).2
  have h3 := commutator_three_cycle (τ := τ) (ρ := s * τ * s⁻¹) (x := x) hx (by
    simp only [Perm.mul_apply, hsx']
    intro e; exact hx (s.injective (e.trans hsx.symm))) (fun y hy => by
    by_contra hcon
    push Not at hcon
    obtain ⟨hy1, hy2⟩ := hcon
    have hy3 : τ (s⁻¹ y) ≠ s⁻¹ y := fun e => hy2 (by
      simp only [Perm.mul_apply, e]; exact s.apply_symm_apply y)
    have hy4 : s⁻¹ y ≠ x := fun e => hy (by rw [Perm.inv_eq_iff_eq] at e; rw [e, hsx])
    refine hσ (s⁻¹ y) (Finset.mem_erase.2 ⟨hy4, Perm.mem_support.2 hy3⟩) ?_
    rw [show σ • s⁻¹ y = y from s.apply_symm_apply y]
    exact Finset.mem_erase.2 ⟨hy, Perm.mem_support.2 hy1⟩)
  have hmem : τ * (s * τ * s⁻¹) * τ⁻¹ * (s * τ * s⁻¹)⁻¹ ∈ Γ := by
    have h4 := Γ.mul_mem (Γ.mul_mem hsΓ hτ) (Γ.inv_mem hsΓ)
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hτ h4) (Γ.inv_mem hτ)) (Γ.inv_mem h4)
  have halt := Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3 hmem
  rw [eq_top_iff]
  intro π _
  rcases Int.units_eq_one_or (Perm.sign π) with h | h
  · exact halt (Perm.mem_alternatingGroup.2 h)
  · have : π * ω⁻¹ ∈ Γ := halt (by
      rw [Perm.mem_alternatingGroup, map_mul, map_inv, h, hsign]; rfl)
    simpa using Γ.mul_mem this hω

end Jordan

end CF.P33
