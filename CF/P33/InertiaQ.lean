module

public import CF.P33.Inertia
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.AdicValuation


@[expose] public section

/-! # P33 · The inertia group of a prime of a Galois number field

For a Galois number field `L` and a prime `𝔓` above `ℓ` the inertia group satisfies `Inert`.
The only input is `|I| = e(𝔓/ℓ)`, applied over `ℚ` and over the fixed field of `I`. -/

namespace CF.P33

open NumberField IsDedekindDomain HeightOneSpectrum WithZero Pointwise

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The inertia group of a prime of `L`, as a subgroup of `Gal(L/ℚ)`. -/
abbrev inertiaGroup (w : HeightOneSpectrum (𝓞 L)) : Subgroup Gal(L/ℚ) :=
  w.asIdeal.inertia Gal(L/ℚ)

theorem inert_fix (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) (x : L) (hx0 : x ≠ 0)
    (hx : ∀ σ : inertiaGroup w, σ • x = x) :
    ∃ n : ℤ, w.valuation L x = w.valuation L (ℓ : L) ^ n := by
  classical
  set I := inertiaGroup w
  let E : IntermediateField ℚ L := FixedPoints.intermediateField I
  haveI : IsGaloisGroup I E L := IsGaloisGroup.subgroup Gal(L/ℚ) ℚ L I
  haveI : IsGaloisGroup I (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing I (𝓞 E) (𝓞 L) E L
  have hℓ0 : (ℓ : 𝓞 L) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
  -- the primes below
  let pE : Ideal (𝓞 E) := w.asIdeal.under (𝓞 E)
  let p : Ideal ℤ := w.asIdeal.under ℤ
  haveI : w.asIdeal.LiesOver pE := ⟨rfl⟩
  haveI : w.asIdeal.LiesOver p := ⟨rfl⟩
  haveI : p.IsPrime := Ideal.IsPrime.under ℤ w.asIdeal
  haveI : pE.IsPrime := Ideal.IsPrime.under (𝓞 E) w.asIdeal
  have hℓp : (ℓ : ℤ) ∈ p := by simpa [p, Ideal.mem_comap] using hw
  have hℓE : (ℓ : 𝓞 E) ∈ pE := by simpa [pE, Ideal.mem_comap] using hw
  have hp0 : p ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hℓp; exact hℓ.out.ne_zero (by exact_mod_cast hℓp)
  have hpE0 : pE ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hℓE; exact hℓ.out.ne_zero (by exact_mod_cast hℓE)
  haveI : p.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp0
  haveI : pE.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hpE0
  have hpspan : p = Ideal.span {(ℓ : ℤ)} := by
    have h1 : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hℓ.out.ne_zero)).2
        (Nat.prime_iff_prime_int.1 hℓ.out)
    have h2 := h1.isMaximal (by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.out.ne_zero)
    exact (h2.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      ((Ideal.span_singleton_le_iff_mem _).2 hℓp)).symm
  let vZ : HeightOneSpectrum ℤ := ⟨p, inferInstance, hp0⟩
  let vE : HeightOneSpectrum (𝓞 E) := ⟨pE, inferInstance, hpE0⟩
  haveI : w.asIdeal.LiesOver vZ.asIdeal := ⟨rfl⟩
  haveI : w.asIdeal.LiesOver vE.asIdeal := ⟨rfl⟩
  -- both ramification indices equal the order of inertia
  have hcard1 : Nat.card I = w.asIdeal.ramificationIdx ℤ := by
    have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) p w.asIdeal
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p w.asIdeal Gal(L/ℚ)] at h1
    exact h1
  have hcard2 : Nat.card I = w.asIdeal.ramificationIdx (𝓞 E) := by
    have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := I) pE w.asIdeal
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx pE w.asIdeal I] at h1
    rw [← h1]
    have h2 : w.asIdeal.inertia I = ⊤ := by
      rw [eq_top_iff]; intro σ _
      exact Ideal.mem_inertia.2 fun y => Ideal.mem_inertia.1 σ.2 y
    rw [h2]; exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
  -- the element lies in the fixed field
  let y : E := ⟨x, fun σ => hx σ⟩
  have hy0 : y ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have h1 := valuation_liesOver L vE w y
  have h2 := valuation_liesOver L vZ w (ℓ : ℚ)
  have hvℓ : vZ.valuation ℚ (ℓ : ℚ) = exp (-1 : ℤ) := by
    have h3 : (ℓ : ℚ) = algebraMap ℤ ℚ (ℓ : ℤ) := by simp
    rw [h3, valuation_of_algebraMap, vZ.intValuation_singleton
      (by exact_mod_cast hℓ.out.ne_zero) hpspan]
  rw [← hcard2] at h1
  rw [← hcard1, hvℓ, map_natCast] at h2
  have h4 : vE.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  refine ⟨-(log (vE.valuation E y)), ?_⟩
  rw [show w.valuation L x = w.valuation L (algebraMap E L y) from rfl, ← h1, ← h2,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  congr 1
  conv_lhs => rw [← exp_log h4]
  rw [← exp_zsmul]; simp

theorem inert (w : HeightOneSpectrum (𝓞 L)) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) : Inert (inertiaGroup w) (w.valuation L) (ℓ : L) := by
  have hinv : ∀ (σ : inertiaGroup w) (r : 𝓞 L),
      w.intValuation (σ • r) = w.intValuation r := fun σ r => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have hσ : σ • w.asIdeal = w.asIdeal :=
      MulAction.mem_stabilizer_iff.1 (Ideal.inertia_le_stabilizer (M := Gal(L/ℚ)) w.asIdeal σ.2)
    have hdiv : ∀ n : ℕ, σ • r ∈ w.asIdeal ^ n ↔ r ∈ w.asIdeal ^ n := fun n => by
      conv_lhs => rw [← hσ, ← smul_pow']
      exact Ideal.smul_mem_pointwise_smul_iff
    refine le_antisymm ?_ ?_
    · have h1 : r ∈ w.asIdeal ^ (multiplicity w.asIdeal (Ideal.span {r})) := by
        rw [← w.intValuation_le_pow_iff_mem, w.intValuation_eq_exp_neg_multiplicity hr]
      rw [w.intValuation_eq_exp_neg_multiplicity hr, w.intValuation_le_pow_iff_mem, hdiv]
      exact h1
    · have hr' : σ • r ≠ 0 := (smul_ne_zero_iff_ne σ).2 hr
      have h1 : σ • r ∈ w.asIdeal ^ (multiplicity w.asIdeal (Ideal.span {σ • r})) := by
        rw [← w.intValuation_le_pow_iff_mem, w.intValuation_eq_exp_neg_multiplicity hr']
      rw [w.intValuation_eq_exp_neg_multiplicity hr', w.intValuation_le_pow_iff_mem, ← hdiv]
      exact h1
  have hinvL : ∀ (σ : inertiaGroup w) (x : L), w.valuation L (σ • x) = w.valuation L x :=
    fun σ x => by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
      rw [smul_div₀', map_div₀, map_div₀]
      have h1 : ∀ r : 𝓞 L, σ • algebraMap (𝓞 L) L r = algebraMap (𝓞 L) L (σ • r) := fun r => rfl
      rw [h1, h1, valuation_of_algebraMap, valuation_of_algebraMap, valuation_of_algebraMap,
        valuation_of_algebraMap, hinv, hinv]
  refine ⟨hinvL, fun σ x hx => ?_, fun x hx0 hx => inert_fix w ℓ hw x hx0 hx,
    by exact_mod_cast hℓ.out.ne_zero, ?_⟩
  · -- an integral element at `w` is a quotient with denominator outside `w`
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b : 𝓞 L, b ∉ w.asIdeal ∧
        x = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b := by
      have h1 : x ∈ (w.valuation L).valuationSubring := hx
      rw [← w.valuationSubringAtPrime_eq_valuationSubring] at h1
      obtain ⟨a, b, hb, h2⟩ := h1
      exact ⟨a, b, hb, by rw [h2, div_eq_mul_inv]⟩
    have hbv : w.valuation L (algebraMap (𝓞 L) L b) = 1 := by
      refine le_antisymm (w.valuation_le_one b) (not_lt.1 fun h => hb ?_)
      exact (w.valuation_lt_one_iff_mem b).1 h
    have hb0 : algebraMap (𝓞 L) L b ≠ 0 := (Valuation.ne_zero_iff (w.valuation L)).1 (by simp [hbv])
    have hσb0 : algebraMap (𝓞 L) L (σ • b) ≠ 0 :=
      (Valuation.ne_zero_iff (w.valuation L)).1 (by
        rw [show algebraMap (𝓞 L) L (σ • b) = σ • algebraMap (𝓞 L) L b from rfl, hinvL, hbv]
        exact one_ne_zero)
    have h1 : σ • (algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b) -
        algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b =
        algebraMap (𝓞 L) L ((σ • a - a) * b - a * (σ • b - b)) /
          (algebraMap (𝓞 L) L (σ • b) * algebraMap (𝓞 L) L b) := by
      rw [smul_div₀', show σ • algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L (σ • a) from rfl,
        show σ • algebraMap (𝓞 L) L b = algebraMap (𝓞 L) L (σ • b) from rfl,
        div_sub_div _ _ hσb0 hb0]
      congr 1
      simp only [map_sub, map_mul]; ring
    rw [h1, map_div₀, map_mul, hbv,
      show algebraMap (𝓞 L) L (σ • b) = σ • algebraMap (𝓞 L) L b from rfl, hinvL, hbv, mul_one,
      div_one]
    refine (w.valuation_lt_one_iff_mem _).2 (sub_mem ?_ ?_)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_inertia.1 σ.2 a)
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_inertia.1 σ.2 b)
  · have : ((ℓ : ℕ) : L) = algebraMap (𝓞 L) L (ℓ : 𝓞 L) := by simp
    rw [this]; exact (w.valuation_lt_one_iff_mem _).2 hw

end CF.P33
