module

public import CF.P33.Main
public import CF.P33.Residue


@[expose] public section

/-! # P33 · Excluding rational relations

The successive divisions by two of Section 6, with all odd denominators cleared. -/

namespace CF.P33

open Finset Polynomial

/-! ### Coefficients of squares -/

theorem coeff_mul_self_odd (P : ℤ[X]) {n : ℕ} (hn : Odd n) :
    (P * P).coeff n = 2 * ∑ i ∈ (range (n + 1)).filter Even, P.coeff i * P.coeff (n - i) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_filter_add_sum_filter_not (range (n + 1)) Even, two_mul]
  congr 1
  have hn' := Nat.odd_iff.1 hn
  refine sum_bij' (fun i _ => n - i) (fun i _ => n - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_filter, mem_range, Nat.even_iff] at hi ⊢; omega
  · intro i hi
    rw [mem_filter, mem_range, Nat.even_iff] at hi ⊢; omega
  · intro i hi
    have := mem_range.1 (mem_filter.1 hi).1; omega
  · intro i hi
    have := mem_range.1 (mem_filter.1 hi).1; omega
  · intro i hi
    have := mem_range.1 (mem_filter.1 hi).1
    rw [mul_comm, show n - (n - i) = i by omega]

/-- If the only odd coefficient at an even index sits at `a`, the odd coefficients of the square are
`2 P_a P_{n-a}` modulo four. -/
theorem coeff_mul_self_mod_four (P : ℤ[X]) {n a : ℕ} (hn : Odd n) (ha : Even a)
    (h : ∀ i, Even i → i ≠ a → (2 : ℤ) ∣ P.coeff i) :
    ∃ k, (P * P).coeff n = 2 * (if a ≤ n then P.coeff a * P.coeff (n - a) else 0) + 4 * k := by
  rw [coeff_mul_self_odd P hn]
  by_cases hle : a ≤ n
  · rw [if_pos hle, ← add_sum_erase _ _ (mem_filter.2 ⟨mem_range.2 (by omega : a < n + 1), ha⟩)]
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ∑ i ∈ ((range (n + 1)).filter Even).erase a,
        P.coeff i * P.coeff (n - i) := dvd_sum fun i hi => by
      rw [mem_erase, mem_filter] at hi
      exact dvd_mul_of_dvd_left (h i hi.2.2 hi.1) _
    exact ⟨k, by rw [hk]; ring⟩
  · rw [if_neg hle]
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ∑ i ∈ (range (n + 1)).filter Even, P.coeff i * P.coeff (n - i) :=
      dvd_sum fun i hi => by
        rw [mem_filter, mem_range] at hi
        exact dvd_mul_of_dvd_left (h i hi.2 (by omega)) _
    exact ⟨k, by rw [hk]; ring⟩

theorem coeff_mul_self_even (P : ℤ[X]) (i : ℕ) : ∃ k, (P * P).coeff (2 * i) = P.coeff i + 2 * k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := congrArg (fun Q => Q.coeff (2 * i)) (ZMod.expand_card (P.map (Int.castRingHom (ZMod 2))))
  rw [show 2 * i = i * 2 by ring, coeff_expand_mul (by norm_num), coeff_map, pow_two, ← Polynomial.map_mul,
    coeff_map, eq_intCast, eq_intCast, ZMod.intCast_eq_intCast_iff] at h
  rw [show 2 * i = i * 2 by ring]
  obtain ⟨k, hk⟩ := h.dvd
  exact ⟨k, by push_cast at hk; linarith⟩

theorem coeff_sq_even (P : ℤ[X]) (i : ℕ) : (P.comp (X ^ 2)).coeff (2 * i) = P.coeff i := by
  rw [← expand_eq_comp_X_pow, show 2 * i = i * 2 by ring, coeff_expand_mul (by norm_num)]

theorem coeff_sq_odd (P : ℤ[X]) {n : ℕ} (hn : Odd n) : (P.comp (X ^ 2)).coeff n = 0 := by
  rw [← expand_eq_comp_X_pow, coeff_expand (by norm_num), if_neg]
  have := Nat.odd_iff.1 hn; omega

/-! ### The arithmetic input -/

/-- The observation polynomial without the factor `X²`, multiplied by the square of the total. -/
noncomputable def obs (S s : ℤ) (F B : ℤ[X]) : ℤ[X] :=
  C (S ^ 2) * B.comp (X ^ 2) - C (2 * S) * F * B + C s * (F * F)

theorem flat_obs {S s : ℤ} {F B : ℤ[X]} (hF : F.eval 1 = S) (hB : B.eval 1 = s) :
    Flat (X ^ 2 * obs S s F B) where
  zero := by rw [coeff_X_pow_mul', if_neg (by norm_num)]
  one := by rw [coeff_X_pow_mul', if_neg (by norm_num)]
  eval := by
    simp only [obs, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_comp, one_pow, hF,
      hB]
    ring
  deriv := by
    simp only [obs, derivative_mul, derivative_add, derivative_sub, derivative_C, derivative_comp,
      derivative_X_pow, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_comp, one_pow,
      hF, hB, eval_zero, eval_natCast, derivative_X]
    push_cast; ring

/-- What the residue lemma supplies for an observation with a rational value. -/
def Allowed (m : ℕ) (R₀ : ℤ[X]) : Prop :=
  (∀ n, Odd (n + 2) → n + 2 ≠ m → n + 2 ≠ m + 2 → (2 : ℤ) ∣ R₀.coeff n) ∧
  (∀ n, m + 3 < n + 2 → (2 : ℤ) ∣ R₀.coeff n) ∧
  ((∀ n, n + 2 = m → (2 : ℤ) ∣ R₀.coeff n) → ∀ n, (2 : ℤ) ∣ R₀.coeff n)

theorem half {P Q : ℤ[X]} (h : C 2 * P = C 2 * Q) : P = Q := by
  have h8 : (C 2 : ℤ[X]) ≠ 0 := by rw [Ne, C_eq_zero]; norm_num
  exact mul_left_cancel₀ h8 h

/-- The common part of the descent: it ends with the odd part of the third quotient. -/
theorem descent {r : ℕ} (hr : Odd r) {S s : ℤ} {F B : ℤ[X]} (hS : ¬ (2 : ℤ) ∣ S)
    (hFr : ¬ (2 : ℤ) ∣ F.coeff r) (hF2 : ∀ j, j ≠ r → (2 : ℤ) ∣ F.coeff j)
    (hF4 : ∀ j, Even j → j ≠ r + 1 → (4 : ℤ) ∣ F.coeff j) (hFn : ¬ (4 : ℤ) ∣ F.coeff (r + 1))
    (hB : ∃ j, ¬ (2 : ℤ) ∣ B.coeff j)
    (hall : ∀ (k : ℕ) (R₀ : ℤ[X]), obs S s F B = C (2 ^ k) * R₀ → Allowed (2 * r + 1) R₀) :
    ∃ E U R₃ : ℤ[X], F = C S * X ^ r + C 2 * E ∧
      B = C s * X ^ r + C 4 * U ∧ ¬ (2 : ℤ) ∣ s ∧
      obs S s F B = C (2 ^ 3) * R₃ ∧
      C 2 * R₃ = C (S ^ 2) * U.comp (X ^ 2) + C s * (E * E) - C (2 * S) * F * U ∧
      (∀ i, (2 : ℤ) ∣ U.coeff i - E.coeff i) ∧
      (∀ n, Odd n → ∃ k, R₃.coeff n =
        (if r + 1 ≤ n then E.coeff (n - (r + 1)) else 0) + (if n = 2 * r + 1 then 1 else 0) + 2 * k) := by
  have hr' := Nat.odd_iff.1 hr
  -- step zero
  have odd0 : ∀ n, Odd n → (2 : ℤ) ∣ (obs S s F B).coeff n := by
    intro n hn
    rw [obs, coeff_add, coeff_sub, coeff_C_mul, coeff_sq_odd B hn, coeff_C_mul, mul_assoc,
      coeff_C_mul, coeff_mul_self_odd F hn]
    exact ⟨-(S * (F * B).coeff n) + s * ∑ i ∈ (range (n + 1)).filter Even,
      F.coeff i * F.coeff (n - i), by ring⟩
  have all0 := (hall 0 (obs S s F B) (by simp)).2.2 fun n hn => odd0 n (by
    rw [Nat.odd_iff]; omega)
  have hBs : ∀ i, (2 : ℤ) ∣ B.coeff i - if i = r then s else 0 := by
    intro i
    have h1 := all0 (2 * i)
    obtain ⟨k, hk⟩ := coeff_mul_self_even F i
    rw [obs, coeff_add, coeff_sub, coeff_C_mul, coeff_sq_even, mul_assoc, coeff_C_mul, coeff_C_mul,
      hk] at h1
    obtain ⟨l, hl⟩ := h1
    obtain ⟨S', hS'⟩ : ∃ S', S = 2 * S' + 1 := ⟨S / 2, by omega⟩
    split_ifs with hi
    · obtain ⟨f, hf⟩ : ∃ f, F.coeff i = 2 * f + 1 := ⟨F.coeff i / 2, by rw [hi]; omega⟩
      rw [hf, hS'] at hl
      exact ⟨l - (2 * S' ^ 2 + 2 * S') * B.coeff i + (2 * S' + 1) * (F * B).coeff (2 * i) -
        s * (f + k) - s, by linear_combination hl⟩
    · obtain ⟨f, hf⟩ := hF2 i hi
      rw [hf, hS'] at hl
      exact ⟨l - (2 * S' ^ 2 + 2 * S') * B.coeff i + (2 * S' + 1) * (F * B).coeff (2 * i) -
        s * (f + k), by linear_combination hl⟩
  have hs : ¬ (2 : ℤ) ∣ s := by
    obtain ⟨j, hj⟩ := hB
    intro h
    have h1 := hBs j
    split_ifs at h1 <;> omega
  -- step one
  obtain ⟨E, hE⟩ : ∃ E, F - C S * X ^ r = C 2 * E := exists_half fun n => by
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]; omega
    · have := hF2 n h; omega
  obtain ⟨V, hV⟩ : ∃ V, B - C s * X ^ r = C 2 * V := exists_half fun n => by
    rw [coeff_sub, coeff_C_mul_X_pow]; exact hBs n
  have hF' : F = C S * X ^ r + C 2 * E := by rw [← hE]; ring
  have hB' : B = C s * X ^ r + C 2 * V := by rw [← hV]; ring
  have e1 : obs S s F B = C (2 ^ 1) *
      (C (S ^ 2) * V.comp (X ^ 2) - C (2 * S) * F * V + C 2 * (C s * (E * E))) := by
    have h1 : B.comp (X ^ 2) = C s * (X ^ r * X ^ r) + C 2 * V.comp (X ^ 2) := by
      rw [hB']; simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]; ring
    rw [obs, h1]
    nth_rewrite 1 [hB']
    rw [hF']
    have hC2 : (C 2 : ℤ[X]) = 2 := map_ofNat C 2
    simp only [C_mul, C_pow]
    linear_combination -(C S ^ 2 * C s * X ^ (2 * r) + C S * C s * X ^ r * C 2 * E) * hC2
  have all1 := (hall 1 _ e1).2.2 fun n hn => by
    have hn' : Odd n := by rw [Nat.odd_iff]; omega
    rw [coeff_add, coeff_sub, coeff_C_mul, coeff_sq_odd V hn', mul_assoc, coeff_C_mul, coeff_C_mul]
    exact ⟨-(S * (F * V).coeff n) + (C s * (E * E)).coeff n, by ring⟩
  obtain ⟨U, hU⟩ : ∃ U, V = C 2 * U := exists_half fun i => by
    have h1 := all1 (2 * i)
    rw [coeff_add, coeff_sub, coeff_C_mul, coeff_sq_even, mul_assoc, coeff_C_mul, coeff_C_mul] at h1
    obtain ⟨l, hl⟩ := h1
    obtain ⟨S', hS'⟩ : ∃ S', S = 2 * S' + 1 := ⟨S / 2, by omega⟩
    rw [hS'] at hl
    exact ⟨l - (2 * S' ^ 2 + 2 * S') * V.coeff i + (2 * S' + 1) * (F * V).coeff (2 * i) -
      (C s * (E * E)).coeff (2 * i), by linear_combination hl⟩
  -- step two
  set R₂ := C (S ^ 2) * U.comp (X ^ 2) + C s * (E * E) - C (2 * S) * F * U with hR₂
  have e2 : obs S s F B = C (2 ^ 2) * R₂ := by
    have h1 : V.comp (X ^ 2) = C 2 * U.comp (X ^ 2) := by rw [hU, mul_comp, C_comp]
    rw [e1, h1, hU, hR₂]; simp only [C_mul, C_pow]; ring
  have all2 := (hall 2 _ e2).2.2 fun n hn => by
    have hn' : Odd n := by rw [Nat.odd_iff]; omega
    rw [hR₂, coeff_sub, coeff_add, coeff_C_mul, coeff_sq_odd U hn', mul_assoc, coeff_C_mul,
      coeff_C_mul, coeff_mul_self_odd E hn']
    exact ⟨-(S * (F * U).coeff n) + s * ∑ i ∈ (range (n + 1)).filter Even,
      E.coeff i * E.coeff (n - i), by ring⟩
  have hs' : ∃ s', s = 2 * s' + 1 := ⟨s / 2, by omega⟩
  have hS'' : ∃ S', S = 2 * S' + 1 := ⟨S / 2, by omega⟩
  obtain ⟨s', hs'⟩ := hs'
  obtain ⟨S', hS'⟩ := hS''
  have hUE : ∀ i, (2 : ℤ) ∣ U.coeff i - E.coeff i := by
    intro i
    obtain ⟨l, hl⟩ := all2 (2 * i)
    obtain ⟨k, hk⟩ := coeff_mul_self_even E i
    rw [hR₂, coeff_sub, coeff_add, coeff_C_mul, coeff_sq_even, mul_assoc, coeff_C_mul, coeff_C_mul,
      hk, hS', hs'] at hl
    exact ⟨l - (2 * S' ^ 2 + 2 * S') * U.coeff i + (2 * S' + 1) * (F * U).coeff (2 * i) -
      s' * (E.coeff i + 2 * k) - k - E.coeff i, by linear_combination hl⟩
  -- step three
  obtain ⟨R₃, hR₃⟩ := exists_half all2
  have hEc : ∀ j, j ≠ r → F.coeff j = 2 * E.coeff j := fun j hj => by
    rw [hF', coeff_add, coeff_C_mul_X_pow, if_neg hj, zero_add, coeff_C_mul]
  have hEev : ∀ i, Even i → i ≠ r + 1 → (2 : ℤ) ∣ E.coeff i := fun i hi h => by
    have h1 := hF4 i hi h
    have h2 := Nat.even_iff.1 hi
    rw [hEc i (by omega)] at h1; omega
  have hEr : ¬ (2 : ℤ) ∣ E.coeff (r + 1) := fun h => hFn (by
    rw [hEc _ (by omega)]; omega)
  refine ⟨E, U, R₃, hF', ?_, hs, ?_, hR₃.symm, hUE, fun n hn => ?_⟩
  · rw [hB', hU, ← mul_assoc, ← C_mul]; norm_num
  · rw [e2, hR₃]; simp only [C_pow]; ring
  have hn' := Nat.odd_iff.1 hn
  obtain ⟨k, hk⟩ := coeff_mul_self_mod_four E hn (a := r + 1) (by rw [Nat.even_iff]; omega) hEev
  -- the product with `F`
  have hFU : ∃ l, (F * U).coeff n = (if n = 2 * r + 1 then 1 else 0) + 2 * l := by
    have h1 : (F * U).coeff n = S * (if r ≤ n then U.coeff (n - r) else 0) + 2 * (E * U).coeff n := by
      rw [hF', add_mul, coeff_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
    rw [h1]
    by_cases h2 : n = 2 * r + 1
    · rw [if_pos (by omega), if_pos h2]
      have h3 := hUE (n - r)
      rw [show n - r = r + 1 by omega] at h3 ⊢
      obtain ⟨v, hv⟩ : ∃ v, U.coeff (r + 1) = 2 * v + 1 := ⟨U.coeff (r + 1) / 2, by omega⟩
      exact ⟨S' * (2 * v + 1) + v + (E * U).coeff n, by rw [hv, hS']; ring⟩
    · rw [if_neg h2]
      split_ifs with h4
      · have h3 := hUE (n - r)
        have h5 := hEev (n - r) (by rw [Nat.even_iff]; omega) (by omega)
        obtain ⟨v, hv⟩ : (2 : ℤ) ∣ U.coeff (n - r) := by omega
        exact ⟨S * v + (E * U).coeff n, by rw [hv]; ring⟩
      · exact ⟨(E * U).coeff n, by ring⟩
  obtain ⟨l, hl⟩ := hFU
  have h3 := congrArg (fun P => P.coeff n) hR₃
  simp only [hR₂] at h3
  rw [coeff_sub, coeff_add, coeff_C_mul, coeff_sq_odd U hn, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, hk, hl, hS', hs'] at h3
  obtain ⟨x, hx⟩ : ∃ x, E.coeff (r + 1) = 2 * x + 1 := ⟨E.coeff (r + 1) / 2, by omega⟩
  rw [hx] at h3
  generalize (if n = 2 * r + 1 then (1 : ℤ) else 0) = δ at *
  split_ifs at h3 ⊢ with h4
  · refine ⟨s' * ((2 * x + 1) * E.coeff (n - (r + 1)) + 2 * k) + x * E.coeff (n - (r + 1)) + k -
      (2 * S' + 1) * l - S' * δ - δ, ?_⟩
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination -h3
  · refine ⟨s' * (2 * k) + k - (2 * S' + 1) * l - S' * δ - δ, ?_⟩
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination -h3

/-- The value of an observation is irrational once its coefficients are not all even. -/
theorem no_integral_relation {M : ℕ} (hM : 3 ≤ M) (z : ℕ → ℕ) {w : ℕ → ℕ}
    (hw : w = fun j => b M j + Lstep M * z j) {δ : ℕ → ℤ} (hδ : ∃ j ≤ M, ¬ (2 : ℤ) ∣ δ j) {u : ℝ}
    (hu : aeval u (gQ w M) = 0)
    (hrat : ∃ c : ℚ, aeval u ((X ^ 2 * obs (Sw w M : ℕ) (∑ j ∈ range (M + 1), δ j)
      (Fz (fun j => (w j : ℤ)) M) (Fz δ M)).map (Int.castRingHom ℚ)) = c) : False := by
  have h : Cong M w := by rw [hw]; exact cong_class hM z
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := r_facts hM
  set S : ℤ := ((Sw w M : ℕ) : ℤ) with hS
  set s : ℤ := ∑ j ∈ range (M + 1), δ j with hs
  set F := Fz (fun j => (w j : ℤ)) M with hF
  set B := Fz δ M with hB
  have hcoeff : ∀ (v : ℕ → ℤ) j, (Fz v M).coeff j = if j ≤ M then v j else 0 := by
    intro v j
    rw [Fz, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    simp only [mem_range, Nat.lt_succ_iff]
  have hFc : ∀ j ≤ M, F.coeff j = w j := fun j hj => by rw [hF, hcoeff, if_pos hj]
  have hF0 : ∀ j, M < j → F.coeff j = 0 := fun j hj => by rw [hF, hcoeff, if_neg (by omega)]
  have heval : ∀ v : ℕ → ℤ, (Fz v M).eval 1 = ∑ j ∈ range (M + 1), v j := fun v => by
    simp [Fz, eval_finsetSum]
  have hFe : F.eval 1 = S := by rw [hF, heval, hS, Sw]; push_cast; rfl
  have hSodd : ¬ (2 : ℤ) ∣ S := by have := h.sum_odd hM; omega
  have hdegF : ∀ v : ℕ → ℤ, (Fz v M).natDegree ≤ M := fun v =>
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := mem_range.1 hj; omega)
  have hdeg : (obs S s F B).natDegree ≤ 2 * M := by
    rw [obs, mul_assoc]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
      rw [natDegree_X_pow, mul_comm]; exact Nat.mul_le_mul_left _ (hdegF δ)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have h1 : B.natDegree ≤ M := hdegF δ
      have h2 : F.natDegree ≤ M := hdegF _
      omega
    · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
      have h2 : F.natDegree ≤ M := hdegF _
      omega
  have hg0 := h.two_coeff 0
  have hg1 := h.two_coeff 1
  rw [coeff_G_one _ (by omega), ← hg0] at hg1
  rw [coeff_G_zero'] at hg0
  have hw0 := h.pos 0 (by omega)
  have hw0' := h.zero
  have hg00 : (gN w M).coeff 0 ≠ 0 := by
    obtain ⟨c, hc, hc'⟩ := h.zero_two hM
    rw [hc]; omega
  have hall : ∀ (k : ℕ) (R₀ : ℤ[X]), obs S s F B = C (2 ^ k) * R₀ → Allowed (2 * r M + 1) R₀ := by
    intro k R₀ hR₀
    have hk : (2 : ℤ) ^ k ≠ 0 := by positivity
    have hX : X ^ 2 * obs S s F B = C (2 ^ k) * (X ^ 2 * R₀) := by rw [hR₀]; ring
    have hflat : Flat (X ^ 2 * R₀) := Flat.of_mul hk (hX ▸ flat_obs hFe (heval δ))
    have hd : (X ^ 2 * R₀).natDegree ≤ (gN w M).natDegree + 3 := by
      rw [← natDegree_C_mul hk, ← hX, h.natDegree hM]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]; omega
    obtain ⟨A, hA⟩ := residue (a₀ := S - w 0) (ρ := S - w 0 - 3 * w 1) (by omega : 0 < 2 * r M + 1)
      (h.irreducible hM) (h.map_two hM) hg00 (by omega)
      (by
        apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
        linear_combination (S - w 0) * hg1 + (3 * (w 1 : ℤ)) * hg0) hd hflat (α := u) hu (by
        obtain ⟨c, hc⟩ := hrat
        refine ⟨c / 2 ^ k, ?_⟩
        rw [hX, Polynomial.map_mul, map_mul, map_C, aeval_C] at hc
        have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h3 : (algebraMap ℚ ℝ) ((Int.castRingHom ℚ) (2 ^ k)) = 2 ^ k := by simp
        rw [h3] at hc
        have h4 : (algebraMap ℚ ℝ) (c / 2 ^ k) = (c : ℝ) / 2 ^ k := by simp
        rw [h4, eq_div_iff h2, ← hc]; ring)
    obtain ⟨h1, h2, h3⟩ := residue_odd ⟨r M, rfl⟩ hA
    have hsh : ∀ n, (X ^ 2 * R₀).coeff (n + 2) = R₀.coeff n := fun n => coeff_X_pow_mul _ _ _
    refine ⟨fun n hn hn1 hn2 => hsh n ▸ h1 (n + 2) hn hn1 hn2, fun n hn => hsh n ▸ h2 (n + 2) hn,
      fun hn n => hsh n ▸ h3 ?_ (n + 2)⟩
    have h4 := hn (2 * r M - 1) (by omega)
    rw [← hsh, show 2 * r M - 1 + 2 = 2 * r M + 1 by omega] at h4
    exact h4
  obtain ⟨E, U, R₃, hFE, hBU, hsodd, hobs, hR₃, hUE, hodd⟩ := descent hr1 hSodd
    (by rw [hFc _ (by omega)]; have := h.one; omega)
    (fun j hj => by
      rcases Nat.lt_or_ge M j with h1 | h1
      · rw [hF0 j h1]; exact dvd_zero _
      · rw [hFc j h1]; have := h.even j h1 hj; omega)
    (fun j hj hj' => by
      rcases Nat.lt_or_ge M j with h1 | h1
      · rw [hF0 j h1]; exact dvd_zero _
      · rw [hFc j h1]; have := h.four j h1 hj' hj; omega)
    (by rw [hFc _ (by omega)]; have := h.next; omega)
    (by
      obtain ⟨j, hj, hj'⟩ := hδ
      exact ⟨j, by rwa [hB, hcoeff, if_pos hj]⟩) hall
  have hall3 := hall 3 R₃ hobs
  have hEc : ∀ j, j ≠ r M → F.coeff j = 2 * E.coeff j := fun j hj => by
    rw [hFE, coeff_add, coeff_C_mul_X_pow, if_neg hj, zero_add, coeff_C_mul]
  have hL8 : (Lstep M : ℕ) % 8 = 0 := Nat.mod_eq_zero_of_dvd (dvd_Lstep M).1
  -- a weight equal to two modulo four gives an odd coefficient of `E`
  have hEodd : ∀ j ≤ M, j ≠ r M → b M j % 4 = 2 → ¬ (2 : ℤ) ∣ E.coeff j := fun j hj hj' hbj => by
    have h1 := hEc j hj'
    rw [hFc j hj, hw] at h1
    have h2 : (b M j + Lstep M * z j) % 4 = 2 := by
      obtain ⟨c, hc⟩ : 8 ∣ Lstep M := (dvd_Lstep M).1
      rw [hc, mul_assoc]; omega
    simp only at h1
    omega
  obtain ⟨-, -, -, l4, l5, l6, -, -, -, l10, l11, l12⟩ := least_values
  obtain ⟨-, -, l3, -, -, -, -, -, -, -, -, -⟩ := least_values
  rcases Nat.lt_or_ge 6 M with h7 | h7
  · -- a forbidden term from the weight at index one
    have h1 : ¬ (2 : ℤ) ∣ E.coeff 1 := by
      have hr : 1 ≠ r M := by
        rcases Nat.even_or_odd M with he | ho
        · have := hr5 he; omega
        · have := hr4 ho; omega
      refine hEodd 1 (by omega) hr ?_
      rw [b_prefix (by omega), if_neg (by decide)]
    have hr4' : 4 ≤ r M := by
      rcases Nat.even_or_odd M with he | ho
      · have := hr5 he; omega
      · have := hr4 ho; omega
    have hro := Nat.odd_iff.1 hr1
    obtain ⟨k, hk⟩ := hodd (r M + 2) (by rw [Nat.odd_iff]; omega)
    have h2 := hall3.1 (r M + 2) (by rw [Nat.odd_iff]; omega) (by omega) (by omega)
    rw [hk, if_pos (by omega), if_neg (by omega), show r M + 2 - (r M + 1) = 1 by omega] at h2
    omega
  rcases hM.eq_or_lt with rfl | hM4
  · -- the quintic case
    have hT3 : T 3 = 4 := by
      obtain ⟨c, hc, hc'⟩ := T_odd (M := 3) (by decide)
      have h5 : c ∣ 4 := ⟨T 3, by rw [mul_comm]; exact hc⟩
      have h6 := Nat.le_of_dvd (by norm_num) h5
      interval_cases c <;> omega
    have hr3' : r 3 = 1 := by decide
    have ha3 : a 3 = 0 := by decide
    have hb0 : b 3 0 = 4 := by rw [b_zero, if_pos rfl]
    have hb1 : b 3 1 = 5 := by
      rw [b_interior (by norm_num) (by norm_num), res2, if_pos hr3'.symm, res3, if_neg (by omega),
        ha3, hT3, show row 3 (1 - 0) = 2 by decide]; exact l3
    have hb2 : b 3 2 = 10 := by
      rw [b_interior (by norm_num) (by norm_num), res2, if_neg (by omega), if_pos (by omega), res3,
        if_neg (by omega), ha3, hT3, show row 3 (2 - 0) = 1 by decide]; exact l5
    have hb3 : b 3 3 = 4 := by rw [b_last (by norm_num), hT3]
    have hL : Lstep 3 = 72 := by rw [Lstep, hT3]; decide
    have hw' : ∀ j, w j = b 3 j + 72 * z j := fun j => by rw [hw, ← hL]
    have hSv : S = w 0 + w 1 + w 2 + w 3 := by
      rw [hS, Sw]; simp [sum_range_succ]
    have f1 : F.coeff 1 = S + 2 * E.coeff 1 := by
      rw [hFE, hr3', coeff_add, coeff_C_mul_X_pow, if_pos rfl, coeff_C_mul]
    have f2 := hEc 2 (by omega)
    have f3 := hEc 3 (by omega)
    have f0 := hEc 0 (by omega)
    have f4 := hEc 4 (by omega)
    have f5 := hEc 5 (by omega)
    rw [hF0 4 (by norm_num)] at f4
    rw [hF0 5 (by norm_num)] at f5
    rw [hFc 0 (by norm_num), hw', hb0] at f0
    rw [hFc 1 (by norm_num), hSv, hw', hw', hw', hw', hb0, hb1, hb2, hb3] at f1
    rw [hFc 2 (by norm_num), hw', hb2] at f2
    rw [hFc 3 (by norm_num), hw', hb3] at f3
    push_cast at f0 f1 f2 f3
    have uz : ∀ j, 3 < j → U.coeff j = 0 := fun j hj => by
      have h1 := congrArg (fun P => P.coeff j) hBU
      simp only [coeff_add, coeff_C_mul, coeff_X_pow] at h1
      rw [hB, hcoeff, if_neg (by omega), if_neg (by omega)] at h1
      omega
    have all3 := hall3.2.2 fun n hn => by
      obtain rfl : n = 1 := by omega
      obtain ⟨k, hk⟩ := hodd 1 (by decide)
      rw [hk, if_neg (by omega), if_neg (by omega)]
      exact ⟨k, by ring⟩
    obtain ⟨R₄, hR₄⟩ := exists_half all3
    have h4 := (hall 4 R₄ (by rw [hobs, hR₄]; simp only [C_pow]; ring)).2.1 5 (by omega)
    have h5 := congrArg (fun P => P.coeff 5) hR₃
    rw [coeff_C_mul, coeff_sub, coeff_add, coeff_C_mul, coeff_sq_odd U (by decide), mul_assoc,
      coeff_C_mul, coeff_C_mul, coeff_mul_self_odd E (by decide),
      show (range (5 + 1)).filter Even = {0, 2, 4} by decide, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h5
    simp only [sum_range_succ, sum_range_zero, sum_insert (by decide : (0 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)), sum_singleton, zero_add] at h5
    rw [hR₄, coeff_C_mul, hF0 4 (by norm_num), hF0 5 (by norm_num)] at h5
    norm_num at h5
    rw [uz 4 (by norm_num), uz 5 (by norm_num), show E.coeff 4 = 0 by omega,
      show E.coeff 5 = 0 by omega, hFc 2 (by norm_num), hFc 3 (by norm_num), hw', hw', hb2, hb3] at h5
    have h6 := hUE 3
    obtain ⟨e2, he2⟩ : ∃ e2, E.coeff 2 = 2 * e2 + 1 := ⟨E.coeff 2 / 2, by omega⟩
    obtain ⟨e3, he3⟩ : ∃ e3, E.coeff 3 = 2 * (2 * e3 + 1) := ⟨E.coeff 3 / 4, by omega⟩
    obtain ⟨u3, hu3⟩ : ∃ u3, U.coeff 3 = 2 * u3 := ⟨U.coeff 3 / 2, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s', s = 2 * s' + 1 := ⟨s / 2, by omega⟩
    obtain ⟨x, hx⟩ := h4
    rw [he2, he3, hu3, hx] at h5
    push_cast at h5
    have h8 : (2 * x : ℤ) = s * ((2 * e2 + 1) * (2 * e3 + 1)) - S * ((10 + 72 * z 2) * u3 +
        (2 + 36 * z 3) * U.coeff 2) := by linarith
    rw [hs'] at h8
    have h9 : (2 * (x + S * ((5 + 36 * z 2) * u3 + (1 + 18 * z 3) * U.coeff 2) -
      (s' * ((2 * e2 + 1) * (2 * e3 + 1)) + 2 * e2 * e3 + e2 + e3)) : ℤ) = 1 := by
      linear_combination h8
    omega
  · -- the three intermediate cases
    have hro := Nat.odd_iff.1 hr1
    have hrM : r M + 2 ≤ M := by omega
    have h1 : ¬ (2 : ℤ) ∣ E.coeff (r M + 2) := by
      refine hEodd _ hrM (by omega) ?_
      have hcases : M = 4 ∨ M = 5 ∨ M = 6 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hr : r 4 = 1 := by decide
        rw [hr, b_interior (by norm_num) (by norm_num), res2, if_neg (by omega), if_neg (by omega),
          if_neg (by decide), res3, if_neg (by decide), show a 4 = 1 by decide,
          T_even (by decide), show row 4 (1 + 2 - 1) = 2 by decide]
        exact congrArg (· % 4) l12
      · have hr : r 5 = 3 := by decide
        rw [hr, show 3 + 2 = 5 by rfl, b_last (by norm_num)]
        obtain ⟨c, hc, hc'⟩ := T_odd (M := 5) (by decide)
        have h5 : c ∣ 6 := ⟨T 5, by rw [mul_comm]; exact hc⟩
        have h6 := Nat.le_of_dvd (by norm_num) h5
        have h7 := T_mod_three 5
        interval_cases c <;> omega
      · have hr : r 6 = 3 := by decide
        rw [hr, b_interior (by norm_num) (by norm_num), res2, if_neg (by omega), if_neg (by omega),
          if_neg (by decide), res3, if_neg (by decide), show a 6 = 4 by decide,
          T_even (by decide), show row 6 (3 + 2 - 4) = 0 by decide]
        exact congrArg (· % 4) l10
    obtain ⟨k, hk⟩ := hodd (2 * r M + 3) (by rw [Nat.odd_iff]; omega)
    have h2 := hall3.1 (2 * r M + 3) (by rw [Nat.odd_iff]; omega) (by omega) (by omega)
    rw [hk, if_pos (by omega), if_neg (by omega),
      show 2 * r M + 3 - (r M + 1) = r M + 2 by omega] at h2
    omega

end CF.P33
