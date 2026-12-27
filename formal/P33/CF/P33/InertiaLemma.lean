import CF.P33.InertiaQ
import CF.P33.Side

/-! # P33 · Lemma 4.1 for the roots of a rational polynomial

A side of horizontal length `s` and slope `-h/s` is recorded through the roots it describes: the
roots `x` with `v(x)^s = v(ℓ)^h`, counted with multiplicity, are `s` in number. -/

namespace CF.P33

open Polynomial NumberField IsDedekindDomain

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- The roots of `f` in `L` of valuation `h/s` at `w`, with multiplicity. -/
noncomputable def sideRoots (f : ℚ[X]) (w : HeightOneSpectrum (𝓞 L)) (ℓ s : ℕ) (h : ℤ) : Multiset L :=
  (f.aroots L).filter fun x => w.valuation L x ^ s = w.valuation L (ℓ : L) ^ h

/-- **Lemma 4.1.** The `s` roots of a side with coprime `h, s` are distinct and form one orbit of
inertia. If `ℓ ∤ s`, inertia acts on them through the powers of one element, which permutes them
in one cycle. -/
theorem inertia_length (f : ℚ[X]) (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) {s : ℕ} {h : ℤ} (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h)
    (hcard : (sideRoots f w ℓ s h).card = s) :
    (sideRoots f w ℓ s h).Nodup ∧
    (∀ x ∈ sideRoots f w ℓ s h, ∀ y ∈ sideRoots f w ℓ s h, ∃ σ : inertiaGroup w, σ • x = y) ∧
    (¬ ℓ ∣ s → ∃ σ : inertiaGroup w,
      (∀ τ : inertiaGroup w, ∃ k : ℤ, ∀ y ∈ sideRoots f w ℓ s h, τ • y = σ ^ k • y) ∧
      ∀ x ∈ sideRoots f w ℓ s h, ∀ y ∈ sideRoots f w ℓ s h, ∃ k : ℤ, σ ^ k • x = y) := by
  classical
  have H := inert w ℓ hw
  set A := sideRoots f w ℓ s h with hA
  have hmem : ∀ x, x ∈ A.toFinset ↔ x ∈ f.aroots L ∧
      w.valuation L x ^ s = w.valuation L (ℓ : L) ^ h := fun x => by
    rw [Multiset.mem_toFinset, hA, sideRoots, Multiset.mem_filter]
  have hS : ∀ (σ : inertiaGroup w), ∀ x ∈ A.toFinset, σ • x ∈ A.toFinset := by
    intro σ x hx
    rw [hmem] at hx ⊢
    refine ⟨?_, by rw [H.inv]; exact hx.2⟩
    rw [mem_aroots] at hx ⊢
    refine ⟨hx.1.1, ?_⟩
    have h1 := aeval_algHom_apply ((σ : Gal(L/ℚ)) : L →ₐ[ℚ] L) x f
    rw [hx.1.2, map_zero] at h1
    exact h1
  obtain ⟨x, hx⟩ : ∃ x, x ∈ A.toFinset := by
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < A.card)
    exact ⟨x, Multiset.mem_toFinset.2 hx⟩
  have hle : A.toFinset.card ≤ s := (Multiset.toFinset_card_le A).trans hcard.le
  have hv : ∀ y ∈ A.toFinset, w.valuation L y ^ s = w.valuation L (ℓ : L) ^ h :=
    fun y hy => ((hmem y).1 hy).2
  obtain ⟨h1, -⟩ := H.single_orbit A.toFinset hS hs hsh hv hle hx
  have horb : ∀ x ∈ A, ∀ y ∈ A, ∃ σ : inertiaGroup w, σ • x = y := fun x hx y hy =>
    (H.single_orbit A.toFinset hS hs hsh hv hle (Multiset.mem_toFinset.2 hx)).2 y
      (Multiset.mem_toFinset.2 hy)
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.1 (h1.trans hcard.symm), horb, fun hℓs => ?_⟩
  have htame : w.valuation L (s : L) = 1 := by
    have := v_int_eq_one (p := ℓ) H.lt (n := (s : ℤ)) (by exact_mod_cast hℓs)
    simpa using this
  obtain ⟨σ, hσ⟩ := H.tame_cyclic A.toFinset hS hs hsh hv h1 htame
  refine ⟨σ, fun τ => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨k, hk⟩ := hσ τ
    exact ⟨k, fun y hy => hk y (Multiset.mem_toFinset.2 hy)⟩
  · obtain ⟨τ, hτ⟩ := horb x hx y hy
    obtain ⟨k, hk⟩ := hσ τ
    exact ⟨k, by rw [← hk x (Multiset.mem_toFinset.2 hx), hτ]⟩

end CF.P33
