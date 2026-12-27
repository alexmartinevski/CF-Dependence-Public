module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime


@[expose] public section

/-! # P33 · Lemma 6.1: a restriction on polynomial observations

Odd denominators are cleared, so all polynomials have integer coefficients. -/

namespace CF.P33

open Polynomial

/-- A polynomial vanishing to order at least two at both `0` and `1`. -/
structure Flat (R : ℤ[X]) : Prop where
  zero : R.coeff 0 = 0
  one : R.coeff 1 = 0
  eval : R.eval 1 = 0
  deriv : (derivative R).eval 1 = 0

theorem Flat.of_mul {R : ℤ[X]} {c : ℤ} (hc : c ≠ 0) (h : Flat (C c * R)) : Flat R := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [coeff_C_mul] at h1 h2
  rw [eval_C_mul] at h3
  rw [derivative_C_mul, eval_C_mul] at h4
  exact ⟨(mul_eq_zero.1 h1).resolve_left hc, (mul_eq_zero.1 h2).resolve_left hc,
    (mul_eq_zero.1 h3).resolve_left hc, (mul_eq_zero.1 h4).resolve_left hc⟩

theorem Flat.sq_dvd {R : ℤ[X]} (h : Flat R) : (X - 1) ^ 2 ∣ R := by
  have h1 : (X - C 1 : ℤ[X]) ∣ R := dvd_iff_isRoot.2 h.eval
  obtain ⟨Q, hQ⟩ := h1
  have h2 := h.deriv
  rw [hQ, derivative_mul] at h2
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h2
  obtain ⟨P, hP⟩ : (X - C 1 : ℤ[X]) ∣ Q := dvd_iff_isRoot.2 h2
  exact ⟨P, by rw [hQ, hP, C_1]; ring⟩

theorem all_even_iff {R : ℤ[X]} : R.map (Int.castRingHom (ZMod 2)) = 0 ↔ ∀ n, (2 : ℤ) ∣ R.coeff n := by
  rw [Polynomial.ext_iff]
  refine forall_congr' fun n => ?_
  rw [coeff_map, coeff_zero, eq_intCast]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

theorem exists_half {R : ℤ[X]} (h : ∀ n, (2 : ℤ) ∣ R.coeff n) : ∃ Q, R = C 2 * Q :=
  C_dvd_iff_dvd_coeff _ _ |>.2 h

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The rational value gives an integral relation with an odd multiplier. -/
theorem odd_relation {g R : ℤ[X]} {m : ℕ} (hm : 0 < m)
    (hirr : Irreducible (g.map (Int.castRingHom ℚ))) (hg2 : g.map (Int.castRingHom (ZMod 2)) = X ^ m)
    {α : E} (hα : aeval α (g.map (Int.castRingHom ℚ)) = 0)
    (hR : ∃ c : ℚ, aeval α (R.map (Int.castRingHom ℚ)) = algebraMap ℚ E c) :
    ∃ (a c : ℤ) (Q : ℤ[X]), ¬ (2 : ℤ) ∣ a ∧ C a * R = C c + g * Q := by
  classical
  obtain ⟨c, hc⟩ := hR
  have hdvd : g.map (Int.castRingHom ℚ) ∣ R.map (Int.castRingHom ℚ) - C c := by
    have h := minpoly.dvd ℚ α (p := R.map (Int.castRingHom ℚ) - C c) (by
      rw [map_sub, hc, aeval_C, sub_self])
    rw [← minpoly.eq_of_irreducible hirr hα] at h
    exact (dvd_mul_right _ _).trans h
  obtain ⟨Q, hQ⟩ := hdvd
  -- a common denominator
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ (c' : ℤ) (Q' : ℤ[X]), C (n : ℤ) * R = C c' + g * Q' := by
    obtain ⟨s, hs, hs'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Q
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have h1 : (C (s * c.den) * R).map (Int.castRingHom ℚ) = (C (s * c.num) +
        g * (C (c.den : ℤ) * IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q)).map
          (Int.castRingHom ℚ) := by
      have h2 : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q).map (Int.castRingHom ℚ) =
          C (s : ℚ) * Q := by
        have := hs'
        rw [show (algebraMap ℤ ℚ) = Int.castRingHom ℚ from rfl] at this
        rw [this]
        ext n
        simp
      have h3 : (c.den : ℚ) * c = c.num := Rat.den_mul_eq_num c
      have h4 : R.map (Int.castRingHom ℚ) = C c + g.map (Int.castRingHom ℚ) * Q := by rw [← hQ]; ring
      simp only [Polynomial.map_mul, Polynomial.map_add, map_C, h2, h4, Int.coe_castRingHom, Int.cast_mul,
        Int.cast_natCast, C_mul, ← h3]
      ring
    have h5 := map_injective _ (Int.castRingHom ℚ).injective_int h1
    have h6 : (0 : ℤ) < c.den := by exact_mod_cast c.den_pos
    refine ⟨(s * c.den).natAbs, Int.natAbs_pos.2 (mul_ne_zero hs0 h6.ne'), ?_⟩
    rcases Int.natAbs_eq (s * c.den) with h7 | h7
    · exact ⟨_, _, by rw [← h7]; exact h5⟩
    · refine ⟨-(s * c.num), -(C (c.den : ℤ) *
        IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q), ?_⟩
      rw [show (((s * c.den).natAbs : ℕ) : ℤ) = -(s * c.den) by omega, C_neg, C_neg, neg_mul, h5]
      ring
  obtain ⟨hn, c', Q', h⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, c', Q', fun h2 => ?_, h⟩
  -- an even multiplier can be halved
  obtain ⟨k, hk⟩ : 2 ∣ Nat.find hex := by exact_mod_cast h2
  have h3 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) h
  rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, hg2, map_C, map_C, hk] at h3
  have h4 : Int.castRingHom (ZMod 2) ((2 * k : ℕ) : ℤ) = 0 := by
    rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨k, by push_cast; rfl⟩
  rw [h4, C_0, zero_mul] at h3
  have h5 : (2 : ℤ) ∣ c' := by
    have := congrArg (fun P => P.coeff 0) h3
    simp only [coeff_zero, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_pow, hm.ne, if_false,
      zero_mul, add_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this.symm
  have h6 : Int.castRingHom (ZMod 2) c' = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h5
  rw [h6, C_0, zero_add] at h3
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h7 : Q'.map (Int.castRingHom (ZMod 2)) = 0 :=
    (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ X_ne_zero)
  obtain ⟨Q'', hQ''⟩ := exists_half (all_even_iff.1 h7)
  obtain ⟨c'', hc''⟩ := h5
  refine Nat.find_min hex (m := k) (by omega) ⟨by omega, c'', Q'', ?_⟩
  have h8 : (C 2 : ℤ[X]) ≠ 0 := by rw [Ne, C_eq_zero]; norm_num
  apply mul_left_cancel₀ h8
  rw [hk, hc'', hQ''] at h
  push_cast at h
  rw [C_mul, C_mul] at h
  linear_combination h

/-- **Lemma 6.1.** If a flat polynomial of degree at most `N + 3` takes a rational value at a root
of `g`, its reduction modulo two is `X ^ m (1 + X)² (A + B X)` with `B = ρ A`, where `ρ` is the
residue of `g'(0) / g(0)`. -/
theorem residue {g R : ℤ[X]} {m : ℕ} (hm : 0 < m) (hirr : Irreducible (g.map (Int.castRingHom ℚ)))
    (hg2 : g.map (Int.castRingHom (ZMod 2)) = X ^ m) (hg0 : g.coeff 0 ≠ 0)
    {a₀ ρ : ℤ} (ha₀ : ¬ (2 : ℤ) ∣ a₀) (hρ : a₀ * g.coeff 1 = ρ * g.coeff 0)
    (hdeg : R.natDegree ≤ g.natDegree + 3) (hflat : Flat R)
    {α : E} (hα : aeval α (g.map (Int.castRingHom ℚ)) = 0)
    (hR : ∃ c : ℚ, aeval α (R.map (Int.castRingHom ℚ)) = algebraMap ℚ E c) :
    ∃ A : ZMod 2, R.map (Int.castRingHom (ZMod 2)) =
      X ^ m * ((1 + X) ^ 2 * (C A + C ((ρ : ZMod 2) * A) * X)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, c, Q, ha, h⟩ := odd_relation hm hirr hg2 hα hR
  have odd1 : ∀ x : ℤ, ¬ (2 : ℤ) ∣ x → (x : ZMod 2) = 1 := fun x hx => by
    have h1 : ((x : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) :=
      (ZMod.intCast_eq_intCast_iff _ _ 2).2 (by unfold Int.ModEq; push_cast; omega)
    simpa using h1
  have hm2 : ∀ P : ℤ[X], ∀ n, (P.map (Int.castRingHom (ZMod 2))).coeff n = (P.coeff n : ZMod 2) :=
    fun P n => by rw [coeff_map, eq_intCast]
  -- the constant vanishes modulo two
  have e0 := congrArg (fun P => P.coeff 0) h
  have e1 := congrArg (fun P => P.coeff 1) h
  simp only [coeff_C_mul, coeff_add, coeff_C_zero, mul_coeff_zero, hflat.zero, mul_zero] at e0
  rw [coeff_C_mul, hflat.one, mul_zero, coeff_add, coeff_C, if_neg one_ne_zero, zero_add,
    mul_coeff_one] at e1
  have hg02 : (2 : ℤ) ∣ g.coeff 0 := by
    have := hm2 g 0
    rw [hg2, coeff_X_pow, if_neg hm.ne] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this.symm
  have hc2 : ((c : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by
    obtain ⟨k, hk⟩ := hg02
    exact ⟨-(k * Q.coeff 0), by rw [hk] at e0; linear_combination -e0⟩)
  have hred : R.map (Int.castRingHom (ZMod 2)) = X ^ m * Q.map (Int.castRingHom (ZMod 2)) := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) h
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, hg2, map_C, map_C, eq_intCast,
      eq_intCast, odd1 a ha, hc2, C_0, C_1, one_mul, zero_add] at h1
    exact h1
  set q := Q.map (Int.castRingHom (ZMod 2)) with hq
  -- the zero at one
  have hdvd : (X - 1 : (ZMod 2)[X]) ^ 2 ∣ q := by
    have h1 := map_dvd (mapRingHom (Int.castRingHom (ZMod 2))) hflat.sq_dvd
    simp only [map_pow, map_sub, coe_mapRingHom, map_X, map_one, Polynomial.map_one] at h1
    rw [hred] at h1
    refine IsCoprime.dvd_of_dvd_mul_left ?_ h1
    exact (IsCoprime.pow (⟨-1, 1, by ring⟩ : IsCoprime (X - 1 : (ZMod 2)[X]) X))
  have hQdeg : Q.natDegree ≤ 3 := by
    by_contra hcon
    have hgne : g ≠ 0 := by rintro rfl; simp at hg0
    have hQne : Q ≠ 0 := by rintro rfl; simp at hcon
    have h1 : (C a * R).natDegree ≤ g.natDegree + 3 := (natDegree_C_mul_le _ _).trans hdeg
    have h2 : (g * Q).natDegree = g.natDegree + Q.natDegree := natDegree_mul hgne hQne
    have h3 : g * Q = C a * R - C c := by rw [h]; ring
    have h4 : (C a * R - C c).natDegree ≤ g.natDegree + 3 := by rw [natDegree_sub_C]; exact h1
    rw [← h3, h2] at h4; omega
  obtain ⟨l, hl⟩ := hdvd
  have two : (2 : (ZMod 2)[X]) = 0 := by
    have h := map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2
    rw [← h, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, C_0]
  have hldeg : l.natDegree ≤ 1 := by
    by_contra hcon
    have hlne : l ≠ 0 := by rintro rfl; simp at hcon
    have hmon : (X - 1 : (ZMod 2)[X]) ≠ 0 := by rw [← C_1]; exact X_sub_C_ne_zero 1
    have h1 := natDegree_mul (pow_ne_zero 2 hmon) hlne
    rw [← hl, natDegree_pow, ← C_1, natDegree_X_sub_C] at h1
    have h2 : q.natDegree ≤ 3 := natDegree_map_le.trans hQdeg
    omega
  obtain ⟨B, A, hAB⟩ := exists_eq_X_add_C_of_natDegree_le_one hldeg
  have hq' : q = (1 + X) ^ 2 * (C A + C B * X) := by
    rw [hl, hAB]; linear_combination (-2 * X) * (C B * X + C A) * two
  have q0 : q.coeff 0 = A := by
    rw [coeff_zero_eq_eval_zero, hq']; simp
  have q1 : q.coeff 1 = B := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [hq', show (1 + X : (ZMod 2)[X]) ^ 2 * (C A + C B * X) =
      C A + C B * X + X ^ 2 * (C A + C B * X) by linear_combination (X * (C A + C B * X)) * two]
    simp [coeff_X_pow_mul', coeff_C]
  have hBA : B = (ρ : ZMod 2) * A := by
    have h1 : ρ * Q.coeff 0 = -(a₀ * Q.coeff 1) := by
      apply mul_left_cancel₀ hg0
      linear_combination (-(Q.coeff 0)) * hρ - a₀ * e1
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) h1
    push_cast at h2
    rw [odd1 a₀ ha₀, one_mul, ← hm2, ← hm2, ← hq, q0, q1] at h2
    have h3 : (2 : ZMod 2) = 0 := rfl
    linear_combination -h2 + B * h3
  exact ⟨A, by rw [hred, hq', hBA]⟩

/-- For odd `m` only two odd exponents can occur, and the degree is at most `m + 3`. -/
theorem residue_odd {R : ℤ[X]} {m : ℕ} (hm : Odd m) {A ρ : ZMod 2}
    (h : R.map (Int.castRingHom (ZMod 2)) = X ^ m * ((1 + X) ^ 2 * (C A + C (ρ * A) * X))) :
    (∀ n, Odd n → n ≠ m → n ≠ m + 2 → (2 : ℤ) ∣ R.coeff n) ∧
    (∀ n, m + 3 < n → (2 : ℤ) ∣ R.coeff n) ∧
    ((2 : ℤ) ∣ R.coeff m → ∀ n, (2 : ℤ) ∣ R.coeff n) := by
  have two : (2 : (ZMod 2)[X]) = 0 := by
    have h := map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2
    rw [← h, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, C_0]
  have h1 : R.map (Int.castRingHom (ZMod 2)) = C A * X ^ m + C (ρ * A) * X ^ (m + 1) +
      C A * X ^ (m + 2) + C (ρ * A) * X ^ (m + 3) := by
    rw [h]; linear_combination (X ^ (m + 1) * (C A + C (ρ * A) * X)) * two
  have h2 : ∀ n, ((R.coeff n : ℤ) : ZMod 2) = (if n = m then A else 0) +
      (if n = m + 1 then ρ * A else 0) + (if n = m + 2 then A else 0) +
        (if n = m + 3 then ρ * A else 0) := fun n => by
    have h3 := congrArg (fun P => P.coeff n) h1
    simp only [coeff_map, eq_intCast, coeff_add, coeff_C_mul_X_pow] at h3
    exact h3
  have hd : ∀ n, ((R.coeff n : ℤ) : ZMod 2) = 0 → (2 : ℤ) ∣ R.coeff n := fun n hn =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hn
  obtain ⟨k, rfl⟩ := hm
  refine ⟨fun n hn h3 h4 => hd n ?_, fun n hn => hd n ?_, fun h3 n => hd n ?_⟩
  · obtain ⟨l, rfl⟩ := hn
    rw [h2, if_neg h3, if_neg (by omega), if_neg h4, if_neg (by omega)]; simp
  · rw [h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  · have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h3
    have h5 := h2 (2 * k + 1)
    rw [h4, if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h5
    have h6 : A = 0 := by simpa using h5.symm
    rw [h2, h6]; simp

end CF.P33
