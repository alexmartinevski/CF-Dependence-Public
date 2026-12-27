module

public import CF.P33.Side
public import Mathlib.RingTheory.Polynomial.GaussLemma


@[expose] public section

/-! # P33 · Irreducibility from the reductions modulo two and three

The argument uses factorizations over `ℤ` only. At `2` the end coefficients leave the degrees
`k, m` for a proper factorization. At `3` one factor takes all roots reducing to zero, so the other
one has degree at most `N - n` and divides the remaining factor `R`. -/

namespace CF.P33

open Polynomial

/-- A reducible integer polynomial has a factorization over `ℤ` into factors of positive degree. -/
theorem exists_int_factor {f : ℤ[X]} (hd : 0 < f.natDegree)
    (h : ¬ Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ A B : ℤ[X], f = A * B ∧ 0 < A.natDegree ∧ 0 < B.natDegree := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hd
  have hc0 : f.content ≠ 0 := content_eq_zero_iff.not.2 hf0
  have hprim := f.isPrimitive_primPart
  have h1 : ¬ Irreducible f.primPart := fun h1 => h (by
    have h2 := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).1 h1
    have h3 : f.map (Int.castRingHom ℚ) =
        C (f.content : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [f.eq_C_content_mul_primPart]
      simp
    rw [h3]
    exact (irreducible_isUnit_mul (isUnit_C.2 (isUnit_iff_ne_zero.2
      (by exact_mod_cast hc0)))).2 h2)
  have hd' : 0 < f.primPart.natDegree := by rwa [natDegree_primPart]
  have hnu : ¬ IsUnit f.primPart := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hd'; exact lt_irrefl _ hd'
  rw [irreducible_iff] at h1
  push Not at h1
  obtain ⟨A, B, hAB, hA, hB⟩ := h1 hnu
  have key : ∀ A B : ℤ[X], f.primPart = A * B → ¬ IsUnit A → 0 < A.natDegree :=
    fun A B hAB hA => Nat.pos_of_ne_zero fun h0 => hA (by
      rw [eq_C_of_natDegree_eq_zero h0]
      refine isUnit_C.2 (hprim _ ⟨B, ?_⟩)
      rw [← eq_C_of_natDegree_eq_zero h0]; exact hAB)
  refine ⟨C f.content * A, B, ?_, ?_, key B A (by rw [hAB, mul_comm]) hB⟩
  · rw [mul_assoc, ← hAB]; exact f.eq_C_content_mul_primPart
  · rw [natDegree_C_mul hc0]; exact key A B hAB hA

theorem dvd_coeff_of_map_eq {p : ℕ} {A : ℤ[X]} {P : (ZMod p)[X]}
    (h : A.map (Int.castRingHom (ZMod p)) = P) (j : ℕ) : (p : ℤ) ∣ A.coeff j ↔ P.coeff j = 0 := by
  rw [← h, coeff_map, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

theorem int_two_adic {x : ℤ} (hx : x ≠ 0) : ∃ (s : ℕ) (u : ℤ), x = 2 ^ s * u ∧ ¬ (2 : ℤ) ∣ u :=
  ⟨_, (Int.finiteMultiplicity_iff (a := 2).2 ⟨by norm_num, hx⟩).exists_eq_pow_mul_and_not_dvd⟩

theorem zmod_two_eq_one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

/-- The factor with reduction `1` modulo `2` takes the whole second side. -/
theorem side_two {f A B : ℤ[X]} {m k : ℕ} (hfAB : f = A * B)
    (hA : A.map (Int.castRingHom (ZMod 2)) = X ^ m) (hB : B.map (Int.castRingHom (ZMod 2)) = 1)
    (hdeg : f.natDegree = m + k) (hBpos : 0 < B.natDegree)
    (hlc : (k = 4 ∧ ∃ c, f.leadingCoeff = 2 * c ∧ ¬ (2 : ℤ) ∣ c) ∨
      (k = 2 ∧ ∃ e c, 1 ≤ e ∧ f.leadingCoeff = 2 ^ (2 * e - 1) * c ∧ ¬ (2 : ℤ) ∣ c ∧
        (2 : ℤ) ^ e ∣ f.coeff (m + 1))) : B.natDegree = k := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    rcases hlc with ⟨-, c, h, hc⟩ | ⟨-, e, c, -, h, hc, -⟩ <;>
    · simp at h; exact hc (by rw [h]; exact dvd_zero _)
  have hA0 : A ≠ 0 := by rintro rfl; exact hf0 (by rw [hfAB, zero_mul])
  have hB0 : B ≠ 0 := by rintro rfl; exact hf0 (by rw [hfAB, mul_zero])
  have hd : A.natDegree + B.natDegree = m + k := by rw [← natDegree_mul hA0 hB0, ← hfAB, hdeg]
  have hAm : m ≤ A.natDegree := by
    have := natDegree_map_le (f := Int.castRingHom (ZMod 2)) (p := A)
    rwa [hA, natDegree_X_pow] at this
  have hlcB : (2 : ℤ) ∣ B.leadingCoeff := (dvd_coeff_of_map_eq (p := 2) hB _).2 (by
    rw [coeff_one, if_neg hBpos.ne'])
  by_contra hne
  have hlt : m < A.natDegree := by omega
  have hlcA : (2 : ℤ) ∣ A.leadingCoeff := (dvd_coeff_of_map_eq (p := 2) hA _).2 (by
    rw [coeff_X_pow, if_neg (by omega)])
  have hlcf : f.leadingCoeff = A.leadingCoeff * B.leadingCoeff := by rw [hfAB, leadingCoeff_mul]
  rcases hlc with ⟨rfl, c, hc, hc'⟩ | ⟨rfl, e, c, he, hc, hc', hdvd⟩
  · obtain ⟨a, ha⟩ := hlcA
    obtain ⟨b, hb⟩ := hlcB
    exact hc' ⟨a * b, by rw [hc, ha, hb] at hlcf; linarith⟩
  · have hB1 : B.natDegree = 1 := by omega
    have hAd : A.natDegree = m + 1 := by omega
    obtain ⟨s, a, ha, ha'⟩ := int_two_adic (leadingCoeff_ne_zero.2 hA0)
    obtain ⟨t, b, hb, hb'⟩ := int_two_adic (leadingCoeff_ne_zero.2 hB0)
    have hs : s + t = 2 * e - 1 := by
      have h1 : (2 : ℤ) ^ (s + t) * (a * b) = 2 ^ (2 * e - 1) * c := by
        rw [← hc, hlcf, ha, hb]; ring
      have h2 : ¬ (2 : ℤ) ∣ a * b := fun h => (Int.prime_two.dvd_or_dvd h).elim ha' hb'
      by_contra hst
      rcases Nat.lt_or_gt_of_ne hst with h | h
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
        rw [hd, add_assoc (s + t) d 1, pow_add 2 (s + t) (d + 1), mul_assoc _ _ c] at h1
        have h3 := mul_left_cancel₀ (show (2 : ℤ) ^ (s + t) ≠ 0 by positivity) h1
        exact h2 ⟨2 ^ d * c, by rw [h3]; ring⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
        rw [hd, add_assoc (2 * e - 1) d 1, pow_add 2 (2 * e - 1) (d + 1),
          mul_assoc _ _ (a * b)] at h1
        have h3 := mul_left_cancel₀ (show (2 : ℤ) ^ (2 * e - 1) ≠ 0 by positivity) h1
        exact hc' ⟨2 ^ d * (a * b), by rw [← h3]; ring⟩
    have hcoef : f.coeff (m + 1) = A.leadingCoeff * B.coeff 0 + A.coeff m * B.leadingCoeff := by
      rw [hfAB, coeff_mul]
      rw [Finset.sum_eq_add_of_mem (s := Finset.antidiagonal (m + 1))
        (f := fun x : ℕ × ℕ => A.coeff x.1 * B.coeff x.2) (m + 1, 0) (m, 1) (by simp) (by simp)
        (by simp) ?_]
      · rw [leadingCoeff, leadingCoeff, hAd, hB1]
      rintro ⟨i, j⟩ hij ⟨h1, h2⟩
      rw [Finset.mem_antidiagonal] at hij
      simp only at hij
      have : 2 ≤ j := by
        by_contra hj
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact h1 (Prod.ext (by simpa using hij) rfl)
        · exact h2 (Prod.ext (by simpa using hij) rfl)
      rw [B.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hB0' : ¬ (2 : ℤ) ∣ B.coeff 0 := fun h => by
      have := (dvd_coeff_of_map_eq (p := 2) hB 0).1 h; simp at this
    have hAm' : ¬ (2 : ℤ) ∣ A.coeff m := fun h => by
      have := (dvd_coeff_of_map_eq (p := 2) hA m).1 h; simp at this
    rw [hcoef, ha, hb] at hdvd
    rcases Nat.lt_or_ge s t with hst | hst
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hst
      have h1 : (2 : ℤ) ^ (s + 1) ∣ 2 ^ s * a * B.coeff 0 + A.coeff m * (2 ^ (s + d + 1) * b) :=
        (pow_dvd_pow 2 (by omega)).trans hdvd
      rw [show 2 ^ s * a * B.coeff 0 + A.coeff m * (2 ^ (s + d + 1) * b) =
        2 ^ s * (a * B.coeff 0 + 2 * (2 ^ d * b * A.coeff m)) by ring, pow_succ] at h1
      have h2 := (mul_dvd_mul_iff_left (by positivity)).1 h1
      exact (Int.prime_two.dvd_or_dvd ((dvd_add_left ⟨_, rfl⟩).1 h2)).elim ha' hB0'
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show t < s by omega)
      have h1 : (2 : ℤ) ^ (t + 1) ∣ 2 ^ (t + d + 1) * a * B.coeff 0 + A.coeff m * (2 ^ t * b) :=
        (pow_dvd_pow 2 (by omega)).trans hdvd
      rw [show 2 ^ (t + d + 1) * a * B.coeff 0 + A.coeff m * (2 ^ t * b) =
        2 ^ t * (A.coeff m * b + 2 * (2 ^ d * a * B.coeff 0)) by ring, pow_succ] at h1
      have h2 := (mul_dvd_mul_iff_left (by positivity)).1 h1
      exact (Int.prime_two.dvd_or_dvd ((dvd_add_left ⟨_, rfl⟩).1 h2)).elim hAm' hb'

/-- The data at three used for irreducibility: the three shapes of the table. -/
def ThreeData (f : ℤ[X]) (m k : ℕ) : Prop :=
  ∃ (n : ℕ) (R : (ZMod 3)[X]), f.map (Int.castRingHom (ZMod 3)) = X ^ n * R ∧ R.eval 0 ≠ 0 ∧
    (n = 0 ∨ ∃ c, f.coeff 0 = 3 * c ∧ ¬ (3 : ℤ) ∣ c) ∧
    (m + k ≤ n + 1 ∨ (m + k ≤ n + 3 ∧ k = 4 ∧ 5 ≤ m) ∨
      (Irreducible R ∧ R.natDegree = 5 ∧ m + k = n + 5 ∧ m ≠ 5))

/-- **Proposition 3.1, irreducibility.** -/
theorem irreducible_of_local {f : ℤ[X]} {m k : ℕ} (hm : 3 ≤ m)
    (hdeg : f.natDegree = m + k) (h2 : f.map (Int.castRingHom (ZMod 2)) = X ^ m)
    (h20 : ∃ c, f.coeff 0 = 2 * c ∧ ¬ (2 : ℤ) ∣ c)
    (hlc : (k = 4 ∧ ∃ c, f.leadingCoeff = 2 * c ∧ ¬ (2 : ℤ) ∣ c) ∨
      (k = 2 ∧ ∃ e c, 1 ≤ e ∧ f.leadingCoeff = 2 ^ (2 * e - 1) * c ∧ ¬ (2 : ℤ) ∣ c ∧
        (2 : ℤ) ^ e ∣ f.coeff (m + 1))) (h3 : ThreeData f m k) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk : k = 4 ∨ k = 2 := hlc.imp And.left And.left
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg; omega
  by_contra hirr
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_int_factor (by omega) hirr
  -- the degrees at two
  have key2 : ∀ A B : ℤ[X], f = A * B → 0 < A.natDegree → 0 < B.natDegree →
      (B.natDegree = k ∨ A.natDegree = k) := by
    intro A B hAB hA hB
    have h1 : A.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) = X ^ m := by
      rw [← Polynomial.map_mul, ← hAB, h2]
    have hu : ∀ P : (ZMod 2)[X], IsUnit P → P = 1 := fun P hP => by
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hP
      have : c = 1 := by
        exact zmod_two_eq_one c hc.ne_zero
      rw [this, C_1]
    have hpow : ∀ P : (ZMod 2)[X], P ∣ X ^ m → ∃ i ≤ m, P = X ^ i := fun P hP => by
      obtain ⟨i, hi, hass⟩ := (dvd_prime_pow prime_X m).1 hP
      obtain ⟨u, hu'⟩ := hass.symm
      exact ⟨i, hi, by rw [← hu', hu _ u.isUnit, mul_one]⟩
    obtain ⟨i, -, hi⟩ := hpow _ ⟨_, h1.symm⟩
    obtain ⟨j, -, hj⟩ := hpow _ ⟨_, (mul_comm _ _).trans h1 |>.symm⟩
    have hij : i + j = m := by
      rw [hi, hj, ← pow_add] at h1
      simpa using congrArg natDegree h1
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact Or.inl (side_two hAB (by rw [hi]; congr 1) (by rw [hj, pow_zero]) hdeg hB hlc)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact Or.inr (side_two (hAB.trans (mul_comm _ _)) (by rw [hj]; congr 1; omega)
        (by rw [hi, pow_zero]) hdeg hA hlc)
    · exfalso
      obtain ⟨a, ha⟩ := (dvd_coeff_of_map_eq (p := 2) hi 0).2 (by simp [hi0.ne])
      obtain ⟨b, hb⟩ := (dvd_coeff_of_map_eq (p := 2) hj 0).2 (by simp [hj0.ne])
      obtain ⟨c, hc, hc'⟩ := h20
      rw [hAB, mul_coeff_zero, ha, hb] at hc
      exact hc' ⟨a * b, by push_cast at hc; linarith⟩
  have hsum : A.natDegree + B.natDegree = m + k := by
    have hA0 : A ≠ 0 := by rintro rfl; simp at hA
    have hB0 : B ≠ 0 := by rintro rfl; simp at hB
    rw [← natDegree_mul hA0 hB0, ← hAB, hdeg]
  obtain ⟨n, R, h3f, hR0, h30, hcase⟩ := h3
  -- one factor is prime to `X` modulo three and divides `R`
  have key3 : ∀ A B : ℤ[X], f = A * B → A.natDegree + B.natDegree = m + k →
      0 < B.natDegree → (B.natDegree = k ∨ A.natDegree = k) →
      (B.map (Int.castRingHom (ZMod 3))).eval 0 ≠ 0 → False := by
    intro A B hAB hsum hB hk' hB0
    have h1 : A.map (Int.castRingHom (ZMod 3)) * B.map (Int.castRingHom (ZMod 3)) = X ^ n * R := by
      rw [← Polynomial.map_mul, ← hAB, h3f]
    have hR : R ≠ 0 := by rintro rfl; simp at hR0
    have hcop : IsCoprime (X ^ n) (B.map (Int.castRingHom (ZMod 3))) := by
      refine IsCoprime.pow_left ((irreducible_X.coprime_iff_not_dvd).2 fun h => hB0 ?_)
      rw [X_dvd_iff, coeff_zero_eq_eval_zero] at h; exact h
    obtain ⟨A1, hA1⟩ := hcop.dvd_of_dvd_mul_right (Dvd.intro _ h1.symm)
    have h2 : A1 * B.map (Int.castRingHom (ZMod 3)) = R :=
      mul_left_cancel₀ (pow_ne_zero n X_ne_zero) (by rw [← h1, hA1, mul_assoc])
    have hA10 : A1 ≠ 0 := by rintro rfl; exact hR (by rw [← h2, zero_mul])
    have hAn : n ≤ A.natDegree := by
      have := natDegree_map_le (f := Int.castRingHom (ZMod 3)) (p := A)
      rw [hA1, natDegree_mul (pow_ne_zero _ X_ne_zero) hA10, natDegree_X_pow] at this
      omega
    rcases hcase with h | ⟨h, h', h''⟩ | ⟨hirrR, hR5, h5, hm5⟩
    · omega
    · omega
    · have hBb : B.map (Int.castRingHom (ZMod 3)) ≠ 0 := fun h => hB0 (by rw [h, eval_zero])
      have hAle := natDegree_map_le (f := Int.castRingHom (ZMod 3)) (p := A)
      have hBle := natDegree_map_le (f := Int.castRingHom (ZMod 3)) (p := B)
      have hd := congrArg natDegree h1
      rw [natDegree_mul (hA1 ▸ mul_ne_zero (pow_ne_zero _ X_ne_zero) hA10) hBb,
        natDegree_mul (pow_ne_zero _ X_ne_zero) hR, natDegree_X_pow, hR5] at hd
      have hBeq : (B.map (Int.castRingHom (ZMod 3))).natDegree = B.natDegree := by
        clear hlc h20 h30 h3f
        omega
      rcases hirrR.isUnit_or_isUnit h2.symm with hu | hu
      · have := congrArg natDegree h2
        rw [natDegree_mul hA10 hBb, natDegree_eq_zero_of_isUnit hu, hR5, hBeq] at this
        clear hlc h20 h30 h3f
        omega
      · have := natDegree_eq_zero_of_isUnit hu
        rw [hBeq] at this
        exact hB.ne' this
  have hor : (B.map (Int.castRingHom (ZMod 3))).eval 0 ≠ 0 ∨
      (A.map (Int.castRingHom (ZMod 3))).eval 0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hb, ha⟩ := hcon
    rw [← coeff_zero_eq_eval_zero] at ha hb
    obtain ⟨a, ha⟩ := (dvd_coeff_of_map_eq (p := 3) (A := A) rfl 0).2 ha
    obtain ⟨b, hb⟩ := (dvd_coeff_of_map_eq (p := 3) (A := B) rfl 0).2 hb
    have h9 : f.coeff 0 = 3 * (3 * (a * b)) := by
      rw [hAB, mul_coeff_zero, ha, hb]; push_cast; ring
    rcases h30 with rfl | ⟨c, hc, hc'⟩
    · apply hR0
      rw [← coeff_zero_eq_eval_zero, ← one_mul R, ← pow_zero (X : (ZMod 3)[X]), ← h3f]
      exact (dvd_coeff_of_map_eq (p := 3) (A := f) rfl 0).1 ⟨_, h9⟩
    · exact hc' ⟨a * b, by linarith⟩
  rcases hor with h | h
  · exact key3 A B hAB hsum hB (key2 A B hAB hA hB) h
  · exact key3 B A (hAB.trans (mul_comm _ _)) (by omega) hA (key2 A B hAB hA hB).symm h

end CF.P33
