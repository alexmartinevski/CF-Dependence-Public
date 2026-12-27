import CF.P33.R9Checks
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Order.GroupWithZero.WithZero
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree

namespace CF.P33.R10
open Polynomial WithZero
variable {K : Type*} [Field K]

noncomputable def wt (v : Valuation K ℤᵐ⁰) (s : ℕ) (w : ℤᵐ⁰) (f : K[X]) (i : ℕ) : ℤᵐ⁰ :=
  v (f.coeff i) ^ s * w ^ i

structure Edge (v : Valuation K ℤᵐ⁰) (s : ℕ) (w : ℤᵐ⁰) (f : K[X]) (a b : ℕ) : Prop where
  pos : wt v s w f a ≠ 0
  right : wt v s w f b = wt v s w f a
  le : ∀ i, wt v s w f i ≤ wt v s w f a
  bounds : ∀ i, wt v s w f i = wt v s w f a → a ≤ i ∧ i ≤ b

end CF.P33.R10

/-!
For a fixed tilt the two extreme maximizers of the coefficient weights are
additive under multiplication. Only the ultrametric inequality and its strict
case are needed. No choice of a root or a uniformizer is used here.
-/

namespace CF.P33.R10

open Polynomial WithZero

variable {K : Type*} [Field K]
variable {v : Valuation K ℤᵐ⁰} {s : ℕ} {w : ℤᵐ⁰}
variable {f g : K[X]} {a b c d : ℕ}

private theorem term_weight (v : Valuation K ℤᵐ⁰) (s : ℕ) (w : ℤᵐ⁰)
    (f g : K[X]) (i j : ℕ) :
    v (f.coeff i * g.coeff j) ^ s * w ^ (i + j) = wt v s w f i * wt v s w g j := by
  unfold wt
  rw [v.map_mul, mul_pow, pow_add, mul_mul_mul_comm]

/-- Some term in the convolution dominates the coefficient of the product. -/
private theorem convolution_bound (v : Valuation K ℤᵐ⁰) (s : ℕ) (w : ℤᵐ⁰)
    (f g : K[X]) (n : ℕ) :
    ∃ i j : ℕ, i + j = n ∧ wt v s w (f * g) n ≤ wt v s w f i * wt v s w g j := by
  let T (ij : ℕ × ℕ) := f.coeff ij.1 * g.coeff ij.2
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_max_image (Finset.antidiagonal n)
    (fun ij => v (T ij)) ⟨(n, 0), Finset.mem_antidiagonal.mpr (Nat.add_zero n)⟩
  have hn : i + j = n := Finset.mem_antidiagonal.mp hij
  have hle : v ((f * g).coeff n) ≤ v (f.coeff i * g.coeff j) := by
    rw [coeff_mul]
    exact v.map_sum_le (f := T) hmax
  refine ⟨i, j, hn, ?_⟩
  rw [← term_weight, hn]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hle s) zero_le

/-- A product of weights attaining the bound must use a maximizing index of
each factor. -/
private theorem bounds_of_product (hf : Edge v s w f a b) (hg : Edge v s w g c d)
    {i j : ℕ} (h : wt v s w f a * wt v s w g c ≤ wt v s w f i * wt v s w g j) :
    (a ≤ i ∧ i ≤ b) ∧ (c ≤ j ∧ j ≤ d) := by
  constructor
  · apply hf.bounds
    refine (hf.le i).antisymm (le_of_not_gt fun hi => ?_)
    exact (not_lt_of_ge h) ((mul_le_mul_of_nonneg_left (hg.le j) zero_le).trans_lt
      (mul_lt_mul_of_pos_right hi (zero_lt_iff.2 hg.pos)))
  · apply hg.bounds
    refine (hg.le j).antisymm (le_of_not_gt fun hj => ?_)
    exact (not_lt_of_ge h) ((mul_le_mul_of_nonneg_right (hf.le i) zero_le).trans_lt
      (mul_lt_mul_of_pos_left hj (zero_lt_iff.2 hf.pos)))

/-- At each endpoint there is a unique dominant summand, so cancellation
cannot lower the valuation in multiplicative notation. -/
private theorem endpoint_weight (hf : Edge v s w f a b) (hg : Edge v s w g c d)
    {i j : ℕ} (hij : (i = a ∧ j = c) ∨ (i = b ∧ j = d)) :
    wt v s w (f * g) (i + j) = wt v s w f a * wt v s w g c := by
  have hm : wt v s w f i * wt v s w g j = wt v s w f a * wt v s w g c := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [hf.right, hg.right]
  have hval : v ((f * g).coeff (i + j)) = v (f.coeff i * g.coeff j) := by
    rw [coeff_mul]
    have hmem : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.mpr rfl
    refine v.map_sum_eq_of_lt (f := fun t : ℕ × ℕ => f.coeff t.1 * g.coeff t.2) hmem ?_
    rintro ⟨k, l⟩ hkl
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hkl
    have he : k + l = i + j := Finset.mem_antidiagonal.mp ha
    apply lt_of_not_ge
    intro hge
    have hav : wt v s w f a * wt v s w g c ≤ wt v s w f k * wt v s w g l := by
      rw [← hm, ← term_weight, ← term_weight, he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hge s) zero_le
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := bounds_of_product hf hg hav
    exact hn (Finset.mem_singleton.mpr (Prod.ext (by change k = i; omega) (by change l = j; omega)))
  change v ((f * g).coeff (i + j)) ^ s * w ^ (i + j) = _
  rw [hval, term_weight, hm]

/-- Additivity of both exposed endpoints of a product at a given slope. -/
theorem Edge.mul (hf : Edge v s w f a b) (hg : Edge v s w g c d)
    (_hs : 0 < s) (_hw : w ≠ 0) : Edge v s w (f * g) (a + c) (b + d) := by
  have hleft := endpoint_weight hf hg (i := a) (j := c) (Or.inl ⟨rfl, rfl⟩)
  have hright := endpoint_weight hf hg (i := b) (j := d) (Or.inr ⟨rfl, rfl⟩)
  refine ⟨?_, hright.trans hleft.symm, ?_, ?_⟩
  · rw [hleft]
    exact mul_ne_zero hf.pos hg.pos
  · intro n
    obtain ⟨i, j, _, hn⟩ := convolution_bound v s w f g n
    rw [hleft]
    exact hn.trans (mul_le_mul (hf.le i) (hg.le j) zero_le zero_le)
  · intro n hn
    obtain ⟨i, j, hij, h⟩ := convolution_bound v s w f g n
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := bounds_of_product hf hg ((hn.trans hleft).symm.le.trans h)
    omega

end CF.P33.R10

namespace CF.P33.R10
open Polynomial WithZero
variable {K : Type*} [Field K]
variable {v : Valuation K ℤᵐ⁰} {s : ℕ} {w : ℤᵐ⁰}
variable {f : K[X]} {a b c d : ℕ}

theorem Edge.unique (hf : Edge v s w f a b) (hg : Edge v s w f c d) :
    a = c ∧ b = d := by
  have he := (hg.le a).antisymm (hf.le c)
  exact ⟨le_antisymm (hf.bounds c he.symm).1 (hg.bounds a he).1,
    le_antisymm (hg.bounds b (hf.right.trans he)).2 (hf.bounds d (hg.right.trans he.symm)).2⟩

private theorem const_edge (v : Valuation K ℤᵐ⁰) {t : K} (ht : t ≠ 0)
    (hs : 0 < s) (w : ℤᵐ⁰) : Edge v s w (C t) 0 0 := by
  have hn : wt v s w (C t) 0 ≠ 0 := by
    simpa [wt] using pow_ne_zero s ((v.ne_zero_iff).2 ht)
  refine ⟨hn, rfl, ?_, ?_⟩
  · rintro (_|n)
    · exact le_rfl
    · simp [wt, coeff_C, zero_pow hs.ne']
  · rintro (_|n) he
    · exact ⟨le_rfl, le_rfl⟩
    · exact (hn (he.symm.trans (by simp [wt, zero_pow hs.ne']))).elim

private theorem linear_edge (v : Valuation K ℤᵐ⁰) (hs : 0 < s) (hw : w ≠ 0) (x : K) :
    ∃ a b, Edge v s w (X - C x) a b ∧ b = a + (if v x ^ s = w then 1 else 0) := by
  have h0 : wt v s w (X - C x) 0 = v x ^ s := by simp [wt, coeff_sub]
  have h1 : wt v s w (X - C x) 1 = w := by simp [wt, coeff_sub]
  have hn (n : ℕ) : wt v s w (X - C x) (n + 2) = 0 := by
    simp [wt, coeff_sub, coeff_X, zero_pow hs.ne']
  rcases lt_trichotomy (v x ^ s) w with h|h|h
  · refine ⟨1, 1, ⟨?_, rfl, ?_, ?_⟩, by simp [h.ne]⟩
    · rw [h1]; exact hw
    · rintro (_|(_|n))
      · rw [h0, h1]; exact h.le
      · exact le_rfl
      · rw [hn]; exact zero_le
    · rintro (_|(_|n)) he
      · exact (h.ne (h0.symm.trans (he.trans h1))).elim
      · exact ⟨le_rfl, le_rfl⟩
      · rw [hn, h1] at he; exact (hw he.symm).elim
  · refine ⟨0, 1, ⟨?_, ?_, ?_, ?_⟩, by simp [h]⟩
    · rw [h0, h]; exact hw
    · rw [h0, h1, h]
    · rintro (_|(_|n))
      · exact le_rfl
      · rw [h1, h0, h]
      · rw [hn]; exact zero_le
    · rintro (_|(_|n)) he
      · exact ⟨le_rfl, Nat.zero_le _⟩
      · exact ⟨Nat.zero_le _, le_rfl⟩
      · rw [hn, h0, h] at he; exact (hw he.symm).elim
  · have hpos : v x ^ s ≠ 0 := zero_lt_iff.mp (lt_of_le_of_lt zero_le h)
    refine ⟨0, 0, ⟨?_, rfl, ?_, ?_⟩, by simp [h.ne']⟩
    · rw [h0]; exact hpos
    · rintro (_|(_|n))
      · exact le_rfl
      · rw [h1, h0]; exact h.le
      · rw [hn]; exact zero_le
    · rintro (_|(_|n)) he
      · exact ⟨le_rfl, le_rfl⟩
      · rw [h1, h0] at he; exact (h.ne he).elim
      · rw [hn, h0] at he; exact (hpos he.symm).elim

private theorem roots_product_edge (v : Valuation K ℤᵐ⁰) (hs : 0 < s) (hw : w ≠ 0)
    (t : Multiset K) : ∃ a b, Edge v s w (t.map (X - C ·)).prod a b ∧
      b = a + (t.filter (fun x => v x ^ s = w)).card := by
  induction t using Multiset.induction_on with
  | empty =>
    exact ⟨0, 0, by simpa using const_edge v (one_ne_zero : (1 : K) ≠ 0) hs w, by simp⟩
  | @cons x t ih =>
    obtain ⟨a, b, he, hb⟩ := ih
    obtain ⟨c, d, hl, hd⟩ := linear_edge v hs hw x
    refine ⟨c + a, d + b, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons]
      exact hl.mul he hs hw
    · by_cases hx : v x ^ s = w <;> simp [hx] at hd ⊢ <;> omega

/-- At a given slope the horizontal width counts all roots of the prescribed
valuation, with multiplicity. No separability or sign condition on the slope. -/
theorem Edge.root_count (hf : Edge v s w f a b) (hs : 0 < s) (hw : w ≠ 0)
    (hsp : f.Splits) :
    (f.roots.filter (fun x => v x ^ s = w)).card = b - a := by
  have hne : f ≠ 0 := by
    intro hz
    exact hf.pos (by simp [hz, wt, zero_pow hs.ne'])
  obtain ⟨c, d, he, hd⟩ := roots_product_edge v hs hw f.roots
  have hconst := const_edge v (leadingCoeff_ne_zero.mpr hne) hs w
  have hprod := hconst.mul he hs hw
  rw [← hsp.eq_prod_roots, zero_add, zero_add] at hprod
  obtain ⟨rfl, rfl⟩ := hf.unique hprod
  omega

end CF.P33.R10

/-! A supporting line of the lower Newton polygon over the p-adic field
cuts out a multiplicative edge after passage to a valued extension. -/

namespace CF.P33.R10
open Polynomial WithZero

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Scaled intercept at a nonzero coefficient for a line of slope −h/s. -/
noncomputable def sideOrd (f : ℚ_[ℓ][X]) (s : ℕ) (h : ℤ) (i : ℕ) : ℤ :=
  (s : ℤ) * Padic.valuation (f.coeff i) + (i : ℤ) * h

/-- The outermost contacts of a lower supporting line are at a and a+s.
All conditions on the ordinates exclude zero coefficients. Positivity of s
is imposed in the transport theorem. -/
structure NewtonSide (f : ℚ_[ℓ][X]) (a s : ℕ) (h : ℤ) : Prop where
  left_ne : f.coeff a ≠ 0
  right_ne : f.coeff (a + s) ≠ 0
  right : sideOrd f s h (a + s) = sideOrd f s h a
  le : ∀ i, f.coeff i ≠ 0 → sideOrd f s h a ≤ sideOrd f s h i
  bounds : ∀ i, f.coeff i ≠ 0 → sideOrd f s h i = sideOrd f s h a → a ≤ i ∧ i ≤ a + s

variable {f : ℚ_[ℓ][X]} {a s : ℕ} {h : ℤ}
variable {K : Type*} [Field K] [Algebra ℚ_[ℓ] K]

theorem NewtonSide.ne_zero (H : NewtonSide f a s h) : f ≠ 0 := by
  intro hf
  exact H.left_ne (by rw [hf, coeff_zero])

/-- The base value of ℓ lies strictly between zero and one. Taking its
integer powers reverses the order on the scaled intercepts, including for
negative h. Hence the contacts become the extreme maximizing indices. -/
theorem NewtonSide.edge (H : NewtonSide f a s h) (hs : 0 < s) (v : Valuation K ℤᵐ⁰)
    (h0 : v (ℓ : K) ≠ 0) (h1 : v (ℓ : K) < 1)
    (hcompat : ∀ x : ℚ_[ℓ], x ≠ 0 →
      v (algebraMap ℚ_[ℓ] K x) = v (ℓ : K) ^ Padic.valuation x) :
    Edge v s (v (ℓ : K) ^ h) (f.map (algebraMap ℚ_[ℓ] K)) a (a + s) := by
  have hw (i : ℕ) (hi : f.coeff i ≠ 0) :
      wt v s (v (ℓ : K) ^ h) (f.map (algebraMap ℚ_[ℓ] K)) i =
        v (ℓ : K) ^ sideOrd f s h i := by
    rw [wt, coeff_map, hcompat _ hi, sideOrd, zpow_add₀ h0, mul_comm (s : ℤ),
      mul_comm (i : ℤ), zpow_mul, zpow_mul _ h, zpow_natCast, zpow_natCast]
  have hz (i : ℕ) (hi : f.coeff i = 0) :
      wt v s (v (ℓ : K) ^ h) (f.map (algebraMap ℚ_[ℓ] K)) i = 0 := by
    rw [wt, coeff_map, hi, map_zero, v.map_zero, zero_pow hs.ne', zero_mul]
  have hanti := zpow_right_strictAnti₀ (zero_lt_iff.2 h0) h1
  constructor
  · rw [hw a H.left_ne]
    exact zpow_ne_zero _ h0
  · rw [hw _ H.right_ne, hw a H.left_ne, H.right]
  · intro i
    by_cases hi : f.coeff i = 0
    · rw [hz i hi]
      exact zero_le
    · rw [hw i hi, hw a H.left_ne]
      exact hanti.antitone (H.le i hi)
  · intro i he
    rw [hw a H.left_ne] at he
    by_cases hi : f.coeff i = 0
    · rw [hz i hi] at he
      exact False.elim (zpow_ne_zero _ h0 he.symm)
    · rw [hw i hi] at he
      exact H.bounds i hi (hanti.injective he)

end CF.P33.R10

/-! Local inertia for P33, Lemma 4.1.
The comparison of the two ramification indices follows the argument of
CF.P33.InertiaQ, now for the integral closure of the p-adic integers. -/

namespace CF.P33.R10
open IsDedekindDomain HeightOneSpectrum WithZero Pointwise

section FiniteExtension

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
  (K : Type*) [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
  {L : Type*} [Field L] [CharZero L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  [FiniteDimensional K L] [IsGalois K L] [SMulCommClass Gal(L/K) A L]
  [IsDedekindDomain (integralClosure A L)] [IsFractionRing (integralClosure A L) L]
  [Module.IsTorsionFree A L]
  (v : HeightOneSpectrum A) [Finite (A ⧸ v.asIdeal)]
  (w : HeightOneSpectrum (integralClosure A L)) [w.asIdeal.LiesOver v.asIdeal]
  (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hpspan : v.asIdeal = Ideal.span {(ℓ : A)})

omit [CharZero L] in
include hpspan hℓ in
private theorem padic_fix (x : L) (hx0 : x ≠ 0)
    (hx : ∀ σ : w.asIdeal.inertia Gal(L/K), σ • x = x) :
    ∃ n : ℤ, w.valuation L x = w.valuation L (ℓ : L) ^ n := by
  classical
  let B := integralClosure A L
  let I := w.asIdeal.inertia Gal(L/K)
  let E : IntermediateField K L := FixedPoints.intermediateField I
  have : IsGaloisGroup I E L := IsGaloisGroup.subgroup Gal(L/K) K L I
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply K E L]
    rfl
  let C := integralClosure A E
  let i := (IsScalarTower.toAlgHom A E L).mapIntegralClosure
  let : Algebra C B := i.toRingHom.toAlgebra
  have : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  have : IsScalarTower C B L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing C E := integralClosure.isFractionRing_of_finite_extension K E
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A K E
  have : IsIntegralClosure B C L := IsIntegralClosure.tower_top (R := A)
  have : Algebra.IsIntegral C B := IsIntegralClosure.isIntegral_algebra C L
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : Module.Finite C B := IsIntegralClosure.finite C E L B
  have : Module.IsTorsionFree C L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap E L).injective.comp (IsFractionRing.injective C E))
  have : Module.IsTorsionFree C B := IsIntegralClosure.isTorsionFree C L
  have : IsGaloisGroup Gal(L/K) A B := IsGaloisGroup.of_isFractionRing Gal(L/K) A B K L
  have : IsGaloisGroup I C B := IsGaloisGroup.of_isFractionRing I C B E L
  let pE : Ideal C := w.asIdeal.under C
  have : pE.IsPrime := Ideal.IsPrime.under C w.asIdeal
  have : pE.LiesOver v.asIdeal := ⟨by
    rw [w.asIdeal.over_def v.asIdeal]
    exact (Ideal.under_under (A := A) (B := C) w.asIdeal).symm⟩
  have hpE0 : pE ≠ ⊥ := by
    have hp : (ℓ : A) ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).1 hpspan.ge
    have hpℓ := (pE.mem_of_liesOver v.asIdeal (ℓ : A)).mp hp
    intro h
    rw [h, Ideal.mem_bot, map_natCast] at hpℓ
    exact hℓ.out.ne_zero (by exact_mod_cast hpℓ)
  let vE : HeightOneSpectrum C := ⟨pE, inferInstance, hpE0⟩
  have : w.asIdeal.LiesOver vE.asIdeal := ⟨rfl⟩
  have : Algebra.HasSeparableResidueFieldsAt C B pE :=
    Algebra.HasSeparableResidueFieldsAt.tower_top (A := A) (C := B) v.asIdeal pE
  -- both ramification indices equal the order of inertia
  have hcard1 : Nat.card I = w.asIdeal.ramificationIdx A := by
    have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) v.asIdeal w.asIdeal
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/K)] at h1
    exact h1
  have hcard2 : Nat.card I = w.asIdeal.ramificationIdx C := by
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
  have h2 := valuation_liesOver L v w (ℓ : K)
  have hvℓ : v.valuation K (ℓ : K) = exp (-1 : ℤ) := by
    have h3 : (ℓ : K) = algebraMap A K (ℓ : A) := by simp
    rw [h3, valuation_of_algebraMap, v.intValuation_singleton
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

include hpspan hℓ in
private theorem padic_inert_at :
    Inert (w.asIdeal.inertia Gal(L/K)) (w.valuation L) (ℓ : L) := by
  let B := integralClosure A L
  have hw : (ℓ : B) ∈ w.asIdeal := by
    have h0 : (ℓ : A) ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).1 hpspan.ge
    simpa using (w.asIdeal.mem_of_liesOver v.asIdeal (ℓ : A)).mp h0
  have hinv : ∀ (σ : w.asIdeal.inertia Gal(L/K)) (r : B),
      w.intValuation (σ • r) = w.intValuation r := fun σ r => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have hσ : σ • w.asIdeal = w.asIdeal :=
      MulAction.mem_stabilizer_iff.1 (Ideal.inertia_le_stabilizer (M := Gal(L/K)) w.asIdeal σ.2)
    have hdiv : ∀ n : ℕ, σ • r ∈ w.asIdeal ^ n ↔ r ∈ w.asIdeal ^ n := fun n => by
      conv_lhs => rw [← show σ • w.asIdeal ^ n = w.asIdeal ^ n from by rw [smul_pow', hσ]]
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
  have hinvL : ∀ (σ : w.asIdeal.inertia Gal(L/K)) (x : L),
      w.valuation L (σ • x) = w.valuation L x :=
    fun σ x => by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
      rw [smul_div₀', map_div₀, map_div₀]
      have h1 : ∀ r : B, σ • algebraMap B L r = algebraMap B L (σ • r) := fun r => rfl
      rw [h1, h1, valuation_of_algebraMap, valuation_of_algebraMap, valuation_of_algebraMap,
        valuation_of_algebraMap, hinv, hinv]
  refine ⟨hinvL, fun σ x hx => ?_, fun x hx0 hx => padic_fix K v w ℓ hpspan x hx0 hx,
    by exact_mod_cast hℓ.out.ne_zero, ?_⟩
  · -- an integral element at `w` is a quotient with denominator outside `w`
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b : B, b ∉ w.asIdeal ∧
        x = algebraMap B L a / algebraMap B L b := by
      have h1 : x ∈ (w.valuation L).valuationSubring := hx
      rw [← w.valuationSubringAtPrime_eq_valuationSubring] at h1
      obtain ⟨a, b, hb, h2⟩ := h1
      exact ⟨a, b, hb, by rw [h2, div_eq_mul_inv]⟩
    have hbv : w.valuation L (algebraMap B L b) = 1 := by
      refine le_antisymm (w.valuation_le_one b) (not_lt.1 fun h => hb ?_)
      exact (w.valuation_lt_one_iff_mem b).1 h
    have hb0 : algebraMap B L b ≠ 0 :=
      (Valuation.ne_zero_iff (w.valuation L)).1 (by rw [hbv]; exact one_ne_zero)
    have hσb0 : algebraMap B L (σ • b) ≠ 0 :=
      (Valuation.ne_zero_iff (w.valuation L)).1 (by
        rw [show algebraMap B L (σ • b) = σ • algebraMap B L b from rfl, hinvL, hbv]
        exact one_ne_zero)
    have h1 : σ • (algebraMap B L a / algebraMap B L b) -
        algebraMap B L a / algebraMap B L b =
        algebraMap B L ((σ • a - a) * b - a * (σ • b - b)) /
          (algebraMap B L (σ • b) * algebraMap B L b) := by
      rw [smul_div₀', show σ • algebraMap B L a = algebraMap B L (σ • a) from rfl,
        show σ • algebraMap B L b = algebraMap B L (σ • b) from rfl,
        div_sub_div _ _ hσb0 hb0]
      congr 1
      simp only [map_sub, map_mul]; ring
    rw [h1, map_div₀, map_mul, hbv,
      show algebraMap B L (σ • b) = σ • algebraMap B L b from rfl, hinvL, hbv, mul_one,
      div_one]
    refine (w.valuation_lt_one_iff_mem _).2 (sub_mem ?_ ?_)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_inertia.1 σ.2 a)
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_inertia.1 σ.2 b)
  · have : ((ℓ : ℕ) : L) = algebraMap B L (ℓ : B) := by simp
    rw [this]; exact (w.valuation_lt_one_iff_mem _).2 hw

end FiniteExtension

/-- Integral ℓ-adic units and their inverses have valuation at most one. -/
private theorem padic_compat {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {L : Type*} [Field L]
    [Algebra ℚ_[ℓ] L] (v : Valuation L ℤᵐ⁰)
    (hle : ∀ x : ℚ_[ℓ], ‖x‖ ≤ 1 → v (algebraMap ℚ_[ℓ] L x) ≤ 1)
    (a : ℚ_[ℓ]) (ha : a ≠ 0) :
    v (algebraMap ℚ_[ℓ] L a) = v (ℓ : L) ^ (Padic.valuation a) := by
  let u := a / (ℓ : ℚ_[ℓ]) ^ a.valuation
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, Padic.norm_p_zpow, ← Padic.norm_eq_zpow_neg_valuation ha,
      div_self (norm_ne_zero_iff.mpr ha)]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hvu : v (algebraMap ℚ_[ℓ] L u) = 1 := by
    refine le_antisymm (hle u hu.le) ?_
    have hh := hle u⁻¹ (by simp [hu])
    rw [map_inv₀, map_inv₀] at hh
    exact (inv_le_one₀ (zero_lt_iff.mpr (by simp [hu0]))).mp hh
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
  have hdecomp : u * (ℓ : ℚ_[ℓ]) ^ a.valuation = a := div_mul_cancel₀ _ (zpow_ne_zero _ hℓ0)
  conv_lhs => rw [← hdecomp]
  rw [map_mul, map_mul, hvu, one_mul, map_zpow₀, map_zpow₀, map_natCast]

/-- For a finite Galois extension of the ℓ-adic field there is a discrete valuation above ℓ.
Its inertia subgroup consists precisely of the automorphisms trivial on all residue classes.
The valuation of every nonzero scalar uses the usual ℓ-adic exponent. -/
theorem padic_inertia (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (L : Type*) [Field L] [Algebra ℚ_[ℓ] L]
    [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L] :
    ∃ (I : Subgroup Gal(L/ℚ_[ℓ])) (v : Valuation L ℤᵐ⁰),
      Inert I v (ℓ : L) ∧
      (∀ σ : Gal(L/ℚ_[ℓ]), σ ∈ I ↔ ∀ x : L, v x ≤ 1 → v (σ • x - x) < 1) ∧
      ∀ a : ℚ_[ℓ], a ≠ 0 → v (algebraMap ℚ_[ℓ] L a) = v (ℓ : L) ^ (Padic.valuation a) := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective
  let : Algebra ℤ_[ℓ] L := ((algebraMap ℚ_[ℓ] L).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] L := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.IsTorsionFree ℤ_[ℓ] L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun _ _ h => IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] ((algebraMap ℚ_[ℓ] L).injective h))
  have : SMulCommClass Gal(L/ℚ_[ℓ]) ℤ_[ℓ] L := ⟨fun σ a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul',
      IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] L, smul_algebraMap]⟩
  let B := integralClosure ℤ_[ℓ] L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain ℤ_[ℓ] ℚ_[ℓ] L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension ℚ_[ℓ] L
  let p := IsLocalRing.maximalIdeal ℤ_[ℓ]
  have hspan : p = Ideal.span {(ℓ : ℤ_[ℓ])} := PadicInt.maximalIdeal_eq_span_p
  have hp : p ≠ ⊥ := by
    rw [hspan, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.out.ne_zero
  let v : HeightOneSpectrum ℤ_[ℓ] := ⟨p, inferInstance, hp⟩
  have : Finite (ℤ_[ℓ] ⧸ v.asIdeal) :=
    Finite.of_equiv (ZMod ℓ) (PadicInt.residueField (p := ℓ)).symm.toEquiv
  obtain ⟨P, hP, hPv⟩ : Nonempty (v.asIdeal.primesOver B) := inferInstance
  let w : HeightOneSpectrum B := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : w.asIdeal.LiesOver v.asIdeal := hPv
  have H := padic_inert_at ℚ_[ℓ] v w ℓ hspan
  refine ⟨_, _, H, fun σ => ⟨fun hσ => H.res ⟨σ, hσ⟩, fun hσ => ?_⟩, ?_⟩
  · apply Ideal.mem_inertia.2
    intro b
    apply (w.valuation_lt_one_iff_mem (K := L) _).1
    change w.valuation L (algebraMap B L (σ • b - b)) < 1
    rw [map_sub]
    exact hσ (algebraMap B L b) (w.valuation_le_one b)
  · have hle (x : ℚ_[ℓ]) (hx : ‖x‖ ≤ 1) :
        w.valuation L (algebraMap ℚ_[ℓ] L x) ≤ 1 := by
      let y : ℤ_[ℓ] := ⟨x, hx⟩
      have hy := w.valuation_le_one (algebraMap ℤ_[ℓ] B y) (K := L)
      change w.valuation L (algebraMap B L (algebraMap ℤ_[ℓ] B y)) ≤ 1 at hy
      rw [← IsScalarTower.algebraMap_apply ℤ_[ℓ] B L,
        IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] L] at hy
      exact hy
    exact padic_compat (w.valuation L) hle

end CF.P33.R10

namespace CF.P33.R10
open Polynomial WithZero
variable {ℓ : ℕ} [Fact ℓ.Prime] {a s : ℕ} {h : ℤ} {f : ℚ_[ℓ][X]}
theorem NewtonSide.root_count (H : NewtonSide f a s h) (hs : 0 < s)
    {K : Type*} [Field K] [Algebra ℚ_[ℓ] K] (hsp : (f.map (algebraMap ℚ_[ℓ] K)).Splits)
    (v : Valuation K ℤᵐ⁰) (h0 : v (ℓ : K) ≠ 0) (h1 : v (ℓ : K) < 1)
    (hcompat : ∀ x : ℚ_[ℓ], x ≠ 0 →
      v (algebraMap ℚ_[ℓ] K x) = v (ℓ : K) ^ Padic.valuation x) :
    (R9.localSide f v ℓ s h).card = s := by
  have he := H.edge hs v h0 h1 hcompat
  have hc := he.root_count hs (zpow_ne_zero h h0) hsp
  rw [Nat.add_sub_cancel_left] at hc
  exact hc

/-- The inertia and orbit conclusions, with the normalization spelled out.
The subgroup is identified by its action on the entire residue ring. -/
def InertiaConclusion (f : ℚ_[ℓ][X]) (s : ℕ) (h : ℤ)
    (L : Type*) [Field L] [Algebra ℚ_[ℓ] L] : Prop :=
  ∃ (I : Subgroup Gal(L/ℚ_[ℓ])) (v : Valuation L ℤᵐ⁰),
    v (ℓ : L) ≠ 0 ∧ v (ℓ : L) < 1 ∧
    (∀ x : ℚ_[ℓ], x ≠ 0 → v (algebraMap ℚ_[ℓ] L x) = v (ℓ : L) ^ Padic.valuation x) ∧
    (∀ σ : Gal(L/ℚ_[ℓ]), σ ∈ I ↔ ∀ x : L, v x ≤ 1 → v (σ • x - x) < 1) ∧
    (R9.localSide f v ℓ s h).card = s ∧
    (∀ σ : I, ∀ x ∈ R9.localSide f v ℓ s h, σ • x ∈ R9.localSide f v ℓ s h) ∧
    (R9.localSide f v ℓ s h).Nodup ∧
    (∀ x ∈ R9.localSide f v ℓ s h, ∀ y ∈ R9.localSide f v ℓ s h, ∃ σ : I, σ • x = y) ∧
    (¬ ℓ ∣ s → ∃ σ : I,
      (∀ τ : I, ∃ k : ℤ, ∀ y ∈ R9.localSide f v ℓ s h, τ • y = σ ^ k • y) ∧
      ∀ x ∈ R9.localSide f v ℓ s h, ∀ y ∈ R9.localSide f v ℓ s h, ∃ k : ℤ, σ ^ k • x = y)

/-- P33, Lemma 4.1. The hypotheses use only coefficients of the polynomial,
a supporting line and coprimality. The splitting field is constructed. -/
theorem lemma_4_1 (H : NewtonSide f a s h) (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h) :
    InertiaConclusion f s h f.SplittingField := by
  have : IsGalois ℚ_[ℓ] f.SplittingField := {}
  obtain ⟨I, v, hI, hres, hcompat⟩ := padic_inertia ℓ f.SplittingField
  have hc := H.root_count hs (SplittingField.splits f) v hI.v0 hI.lt hcompat
  refine ⟨I, v, hI.v0, hI.lt, hcompat, hres, hc, ?_, R9.inertia_over_base f v ℓ I hI hs hsh hc⟩
  intro σ x hx
  rw [R9.localSide, Multiset.mem_filter] at hx ⊢
  refine ⟨?_, by rw [hI.inv]; exact hx.2⟩
  rw [mem_aroots] at hx ⊢
  refine ⟨hx.1.1, ?_⟩
  have he := aeval_algHom_apply
    ((σ : f.SplittingField ≃ₐ[ℚ_[ℓ]] f.SplittingField) : f.SplittingField →ₐ[ℚ_[ℓ]] f.SplittingField) x f
  rw [hx.1.2, map_zero] at he
  exact he

end CF.P33.R10
