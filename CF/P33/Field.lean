module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.GroupAction.MultiplePrimitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Solvable


@[expose] public section

/-! # P33 · Lemma 5.1: passing from a point to its value

A polynomial observation of the roots of an irreducible polynomial with primitive Galois action is
either injective on the roots or a rational constant. -/

namespace CF.P33

open Polynomial MulAction IntermediateField
open scoped Pointwise

variable {f : ℚ[X]}

/-- **The dichotomy.** A polynomial with rational coefficients is injective on the roots or takes
one rational value at all of them. -/
theorem injective_or_const (hirr : Irreducible f)
    (hprim : IsPreprimitive f.Gal (f.rootSet f.SplittingField)) (h : ℚ[X]) :
    Function.Injective (fun x : f.rootSet f.SplittingField => aeval (x : f.SplittingField) h) ∨
      ∃ c : ℚ, ∀ x : f.rootSet f.SplittingField,
        aeval (x : f.SplittingField) h = algebraMap ℚ f.SplittingField c := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hinj, hconst⟩ := hcon
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨x, y, hxy, hne⟩ := hinj
  have hequi : ∀ (σ : f.Gal) (z : f.rootSet f.SplittingField),
      aeval ((σ • z : f.rootSet f.SplittingField) : f.SplittingField) h =
        σ (aeval (z : f.SplittingField) h) := fun σ z =>
    (aeval_algHom_apply (AlgEquiv.toAlgHom (A₁ := f.SplittingField) (A₂ := f.SplittingField) σ) (z : f.SplittingField) h)
  set c := aeval (x : f.SplittingField) h with hc
  set B : Set (f.rootSet f.SplittingField) := {z | aeval (z : f.SplittingField) h = c} with hB
  have hblock : IsBlock f.Gal B := by
    rw [isBlock_iff_smul_eq_of_mem]
    intro σ z hz hσz
    have h1 : σ c = c := by
      rw [hB, Set.mem_setOf_eq] at hz hσz
      rw [hequi, hz] at hσz; exact hσz
    ext v
    rw [Set.mem_smul_set_iff_inv_smul_mem, hB, Set.mem_setOf_eq, Set.mem_setOf_eq, hequi]
    constructor
    · intro h2
      have h3 := congrArg σ h2
      rw [h1] at h3
      rw [← h3]
      exact (AlgEquiv.apply_symm_apply σ _).symm
    · intro h2
      rw [h2]
      conv_lhs => rw [← h1]
      exact AlgEquiv.symm_apply_apply σ _
  have huniv : B = Set.univ := by
    rcases hprim.isTrivialBlock_of_isBlock hblock with h1 | h1
    · exact absurd (h1 (rfl : x ∈ B) (hxy.symm : y ∈ B)) hne
    · exact h1
  have hall : ∀ z : f.rootSet f.SplittingField, aeval (z : f.SplittingField) h = c := fun z => by
    have : z ∈ B := huniv ▸ Set.mem_univ z
    exact this
  haveI : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field hirr.separable
  have hbot : c ∈ (⊥ : IntermediateField ℚ f.SplittingField) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    have h2 := hequi σ x
    rw [hall] at h2; exact h2.symm
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hbot
  exact hconst ⟨q, fun z => by rw [hall z, hq]⟩

variable {E : Type*} [Field E] [Algebra ℚ E]

theorem dvd_of_root (hirr : Irreducible f) {α : E} (hα : aeval α f = 0) {q : ℚ[X]}
    (hq : aeval α q = 0) : f ∣ q := by
  have h := minpoly.dvd ℚ α hq
  rw [← minpoly.eq_of_irreducible hirr hα] at h
  exact (dvd_mul_right f _).trans h

theorem exists_root_splitting (hirr : Irreducible f) :
    ∃ x : f.SplittingField, x ∈ f.rootSet f.SplittingField := by
  have hdeg : f.degree ≠ 0 := (degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := (SplittingField.splits f).exists_eval_eq_zero (by rwa [degree_map])
  exact ⟨x, (mem_rootSet_of_ne hirr.ne_zero).2 (by rwa [aeval_def, eval₂_eq_eval_map])⟩

/-- A rational constant at the roots in the splitting field is a congruence modulo `f`. -/
theorem dvd_sub_of_const (hirr : Irreducible f) {h : ℚ[X]} {c : ℚ}
    (hc : ∀ x : f.rootSet f.SplittingField,
      aeval (x : f.SplittingField) h = algebraMap ℚ f.SplittingField c) : f ∣ h - C c := by
  obtain ⟨x, hx⟩ := exists_root_splitting hirr
  have hx0 := ((mem_rootSet_of_ne hirr.ne_zero).1 hx)
  refine dvd_of_root hirr hx0 ?_
  rw [map_sub, hc ⟨x, hx⟩, aeval_C, sub_self]

/-- **No proper intermediate field.** At a root of `f` a polynomial value is rational or generates
the field of the root. -/
theorem value_rational_or_generates (hirr : Irreducible f)
    (hprim : IsPreprimitive f.Gal (f.rootSet f.SplittingField)) {α : E} (hα : aeval α f = 0)
    (h : ℚ[X]) : (∃ c : ℚ, f ∣ h - C c ∧ aeval α h = algebraMap ℚ E c) ∨
      ℚ⟮aeval α h⟯ = ℚ⟮α⟯ := by
  rcases injective_or_const hirr hprim h with hinj | ⟨c, hc⟩
  · right
    have hαint : IsIntegral ℚ α := (isAlgebraic_iff_isIntegral.1 ⟨f, hirr.ne_zero, hα⟩)
    have hle : ℚ⟮aeval α h⟯ ≤ ℚ⟮α⟯ := by
      rw [adjoin_simple_le_iff]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ α)
    haveI : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hαint
    refine IntermediateField.eq_of_le_of_finrank_le hle ?_
    have hdegα : Module.finrank ℚ ℚ⟮α⟯ = f.natDegree := by
      rw [adjoin.finrank hαint, ← minpoly.eq_of_irreducible hirr hα,
        natDegree_mul_C (by simpa using hirr.ne_zero)]
    have hβint : IsIntegral ℚ (aeval α h) := 
      adjoin_le_integralClosure hαint (aeval_mem_adjoin_singleton ℚ α)
    rw [hdegα, adjoin.finrank hβint]
    set q := minpoly ℚ (aeval α h) with hq
    have hq0 : q ≠ 0 := minpoly.ne_zero hβint
    have hdvd : f ∣ q.comp h := by
      refine dvd_of_root hirr hα ?_
      rw [aeval_comp]; exact minpoly.aeval _ _
    -- the values at the conjugates are distinct roots of `q`
    have hmem : ∀ x : f.rootSet f.SplittingField,
        aeval (x : f.SplittingField) h ∈ q.rootSet f.SplittingField := fun x => by
      rw [mem_rootSet_of_ne hq0, ← aeval_comp]
      obtain ⟨s, hs⟩ := hdvd
      rw [hs, map_mul, (mem_rootSet_of_ne hirr.ne_zero).1 x.2, zero_mul]
    have hcard : Fintype.card (f.rootSet f.SplittingField) ≤
        Fintype.card (q.rootSet f.SplittingField) :=
      Fintype.card_le_of_injective (fun x => ⟨_, hmem x⟩) fun x y hxy =>
        hinj (congrArg Subtype.val hxy)
    rw [card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f)] at hcard
    refine hcard.trans ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ncard_rootSet_le q _
  · left
    have h1 := dvd_sub_of_const hirr hc
    refine ⟨c, h1, ?_⟩
    obtain ⟨s, hs⟩ := h1
    have h2 := congrArg (aeval α) hs
    rw [map_mul, hα, zero_mul, map_sub, aeval_C, sub_eq_zero] at h2
    exact h2

/-- A polynomial congruent to a constant modulo `f` with `f ∣ h'` has large degree. -/
theorem sq_dvd_of_const (hirr : Irreducible f) {h : ℚ[X]} {c : ℚ} (h1 : f ∣ h - C c)
    (h2 : f ∣ derivative h) : f ^ 2 ∣ h - C c := by
  obtain ⟨s, hs⟩ := h1
  have h3 := congrArg derivative hs
  rw [derivative_sub, derivative_C, sub_zero, derivative_mul] at h3
  have h4 : f ∣ derivative f * s := by
    rw [h3] at h2
    exact (dvd_add_left (dvd_mul_right f _)).1 h2
  have h5 : IsCoprime f (derivative f) := hirr.separable
  obtain ⟨t, ht⟩ := h5.dvd_of_dvd_mul_left h4
  exact ⟨t, by rw [hs, ht]; ring⟩

theorem no_const_of_degree (hirr : Irreducible f) {h : ℚ[X]} (hh : 0 < h.natDegree)
    (hdeg : h.natDegree < 2 * f.natDegree) (h2 : f ∣ derivative h) (c : ℚ) : ¬ f ∣ h - C c := by
  intro h1
  have h3 := sq_dvd_of_const hirr h1 h2
  have h4 : h - C c ≠ 0 := fun h0 => by
    rw [sub_eq_zero] at h0; rw [h0, natDegree_C] at hh; omega
  have h5 := natDegree_le_of_dvd h3 h4
  rw [natDegree_pow, natDegree_sub_C] at h5
  omega

/-- **Lemma 5.1.** -/
theorem retention (hirr : Irreducible f)
    (hprim : IsPreprimitive f.Gal (f.rootSet f.SplittingField)) {h : ℚ[X]}
    (hh : 0 < h.natDegree) (hdeg : h.natDegree < 2 * f.natDegree) (h2 : f ∣ derivative h)
    {α : E} (hα : aeval α f = 0) : ℚ⟮aeval α h⟯ = ℚ⟮α⟯ := by
  rcases value_rational_or_generates hirr hprim hα h with ⟨c, h1, -⟩ | h1
  · exact absurd h1 (no_const_of_degree hirr hh hdeg h2 c)
  · exact h1

/-- The critical values at distinct roots are distinct, in every field. -/
theorem values_injective (hirr : Irreducible f)
    (hprim : IsPreprimitive f.Gal (f.rootSet f.SplittingField)) {h : ℚ[X]}
    (hh : 0 < h.natDegree) (hdeg : h.natDegree < 2 * f.natDegree) (h2 : f ∣ derivative h)
    {α β : E} (hα : aeval α f = 0) (hβ : aeval β f = 0) (hαβ : aeval α h = aeval β h) : α = β := by
  let Ω := AlgebraicClosure E
  let φ : f.SplittingField →ₐ[ℚ] Ω := IsSplittingField.lift f.SplittingField f
    (IsAlgClosed.splits _)
  have himg : ∀ γ : E, aeval γ f = 0 → ∃ x : f.rootSet f.SplittingField,
      φ x = algebraMap E Ω γ := fun γ hγ => by
    have h3 : algebraMap E Ω γ ∈ f.rootSet Ω := by
      rw [mem_rootSet_of_ne hirr.ne_zero, aeval_algebraMap_apply, hγ, map_zero]
    rw [← (SplittingField.splits f).image_rootSet φ] at h3
    obtain ⟨x, hx, hx'⟩ := h3
    exact ⟨⟨x, hx⟩, hx'⟩
  obtain ⟨x, hx⟩ := himg α hα
  obtain ⟨y, hy⟩ := himg β hβ
  rcases injective_or_const hirr hprim h with hinj | ⟨c, hc⟩
  · have hxy : x = y := hinj (by
      apply φ.injective
      show φ (aeval (x : f.SplittingField) h) = φ (aeval (y : f.SplittingField) h)
      rw [← aeval_algHom_apply, ← aeval_algHom_apply, hx, hy, aeval_algebraMap_apply,
        aeval_algebraMap_apply, hαβ])
    apply (algebraMap E Ω).injective
    rw [← hx, ← hy, hxy]
  · exact absurd (dvd_sub_of_const hirr hc) (no_const_of_degree hirr hh hdeg h2 c)

/-! ### The full symmetric group -/

/-- Every permutation of the roots is realized. -/
def FullSym (f : ℚ[X]) : Prop := ∀ π : Equiv.Perm (f.rootSet f.SplittingField),
  ∃ σ : Gal(f.SplittingField/ℚ), ∀ x : f.rootSet f.SplittingField, σ (x : f.SplittingField) = π x

theorem FullSym.preprimitive (hs : FullSym f) :
    IsPreprimitive f.Gal (f.rootSet f.SplittingField) := by
  let φ : f.rootSet f.SplittingField →ₑ[(MulAction.toPermHom f.Gal (f.rootSet f.SplittingField))]
      f.rootSet f.SplittingField := ⟨id, fun _ _ => rfl⟩
  have hsurj : Function.Surjective
      (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)) := fun π => by
    obtain ⟨σ, hσ⟩ := hs π
    exact ⟨σ, Equiv.ext fun x => Subtype.ext (hσ x)⟩
  exact (MulAction.isPreprimitive_congr (f := φ) hsurj Function.bijective_id).2 inferInstance

/-- The Galois group of the splitting field is the full symmetric group. -/
theorem FullSym.mulEquiv (hs : FullSym f) (hirr : Irreducible f) :
    Nonempty (Gal(f.SplittingField/ℚ) ≃* Equiv.Perm (Fin f.natDegree)) := by
  have hinj : Function.Injective
      (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)) := fun σ τ h =>
    Gal.ext f fun x hx => congrArg Subtype.val (Equiv.ext_iff.1 h ⟨x, hx⟩)
  have hsurj : Function.Surjective
      (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)) := fun π => by
    obtain ⟨σ, hσ⟩ := hs π
    exact ⟨σ, Equiv.ext fun x => Subtype.ext (hσ x)⟩
  have hcard : Fintype.card (f.rootSet f.SplittingField) = Fintype.card (Fin f.natDegree) := by
    rw [card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f), Fintype.card_fin]
  exact ⟨(MulEquiv.ofBijective _ ⟨hinj, hsurj⟩).trans
    (Fintype.equivOfCardEq hcard).permCongrHom⟩

/-- The splitting field of `f` is a normal closure of the field of any of its roots. -/
theorem isNormalClosure_root (hirr : Irreducible f) {α : E} (hα : aeval α f = 0) :
    IsNormalClosure ℚ ℚ⟮α⟯ f.SplittingField := by
  have hαint : IsIntegral ℚ α := (isAlgebraic_iff_isIntegral.1 ⟨f, hirr.ne_zero, hα⟩)
  haveI : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hαint
  have hmin : minpoly ℚ (AdjoinSimple.gen ℚ α) = f * C f.leadingCoeff⁻¹ := by
    rw [minpoly_gen, minpoly.eq_of_irreducible hirr hα]
  obtain ⟨x, hx⟩ := exists_root_splitting hirr
  let φ : ℚ⟮α⟯ →ₐ[ℚ] f.SplittingField := (algHomAdjoinIntegralEquiv ℚ hαint).symm ⟨x, by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hαint, ?_⟩
    rw [← minpoly.eq_of_irreducible hirr hα, map_mul,
      (mem_rootSet_of_ne hirr.ne_zero).1 hx, zero_mul]⟩
  refine ⟨fun y => ?_, ?_⟩
  · rw [← minpoly.algHom_eq φ φ.injective y]
    exact Normal.splits (inferInstanceAs (Normal ℚ f.SplittingField)) _
  · rw [eq_top_iff]
    have h1 : adjoin ℚ (f.rootSet f.SplittingField) = ⊤ :=
      
      (isSplittingField_iff_intermediateField.1 (inferInstance : f.IsSplittingField ℚ f.SplittingField)).2
    rw [← h1]
    refine le_trans ?_ (le_iSup (fun y : ℚ⟮α⟯ => adjoin ℚ ((minpoly ℚ y).rootSet f.SplittingField))
      (AdjoinSimple.gen ℚ α))
    refine adjoin.mono _ _ _ fun y hy => ?_
    rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)), hmin, map_mul,
      (mem_rootSet_of_ne hirr.ne_zero).1 hy, zero_mul]

/-- The normal closure of a field `ℚ(α)`, `f(α) = 0`, has the full symmetric group. -/
theorem FullSym.normalClosure (hs : FullSym f) (hirr : Irreducible f) {α : E}
    (hα : aeval α f = 0) (L : Type*) [Field L] [Algebra ℚ L] [IsNormalClosure ℚ ℚ⟮α⟯ L] :
    Nonempty (Gal(L/ℚ) ≃* Equiv.Perm (Fin f.natDegree)) := by
  haveI := isNormalClosure_root hirr hα
  obtain ⟨e⟩ := hs.mulEquiv hirr
  exact ⟨(AlgEquiv.autCongr (IsNormalClosure.equiv (F := ℚ) (K := ℚ⟮α⟯) (L := L)
    (L' := f.SplittingField))).trans e⟩

/-- **Corollary 5.2**, for the roots of a polynomial with the full symmetric group. -/
theorem FullSym.not_radical (hs : FullSym f) (hirr : Irreducible f) (h5 : 5 ≤ f.natDegree)
    {α : E} (hα : aeval α f = 0) : α ∉ solvableByRad ℚ E := by
  intro h
  have h1 : Group.IsSolvable f.Gal := isSolvable_gal_of_irreducible h hirr hα
  obtain ⟨e⟩ := hs.mulEquiv hirr
  refine Equiv.Perm.not_isSolvable (Fin f.natDegree) (by simpa using h5) ?_
  haveI : Group.IsSolvable Gal(f.SplittingField/ℚ) := h1
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end CF.P33
