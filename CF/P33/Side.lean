module

public import CF.P33.Inertia
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic


@[expose] public section

/-! # P33 · Counting roots by reduction modulo a prime

Let `f = a ∏ (X - α)` have integer coefficients and a nonzero reduction modulo `p`. After dividing
the factors with `v α > 1` by `-α` the product is integral and primitive. Hence
`v(a) ∏ max(1, v α) = 1`, the reduced degree counts the roots with `v α ≤ 1`, and the order of the
reduction at zero counts the roots with `v α < 1`. -/

namespace CF.P33

open Polynomial WithZero

variable {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰} {p : ℕ} [hp : Fact p.Prime]

theorem v_int_le (v : Valuation K ℤᵐ⁰) (n : ℤ) : v (n : K) ≤ 1 := by
  have := (algebraMap ℤ v.integer n).2
  rw [Valuation.mem_integer_iff] at this
  simpa using this

theorem v_int_eq_one (hv : v (p : K) < 1) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : v (n : K) = 1 := by
  refine le_antisymm (v_int_le v n) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 hn
  have h1 : (1 : K) = (a : K) * (p : K) + (b : K) * (n : K) := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this; exact this.symm
  have h2 : v (1 : K) < 1 := by
    rw [h1]
    refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul_left (v_int_le v a) _).trans_lt (by rwa [one_mul])
    · rw [map_mul]; exact (mul_le_mul_left (v_int_le v b) _).trans_lt (by rwa [one_mul])
  rw [map_one] at h2; exact lt_irrefl _ h2

theorem v_int_lt_one_iff (hv : v (p : K) < 1) (n : ℤ) : v (n : K) < 1 ↔ (p : ℤ) ∣ n := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn; exact h.ne (v_int_eq_one hv hn)
  · rintro ⟨m, rfl⟩
    push_cast
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hv (v_int_le v m)

/-- The valuation of `p ^ j u` with `u` prime to `p`. -/
theorem v_int_pow (hv : v (p : K) < 1) {n u : ℤ} {j : ℕ} (hn : n = (p : ℤ) ^ j * u)
    (hu : ¬ (p : ℤ) ∣ u) : v (n : K) = v (p : K) ^ j := by
  rw [hn]; push_cast
  rw [map_mul, map_pow, v_int_eq_one hv hu, mul_one]

theorem residue_eq_zero {r : v.valuationSubring} :
    IsLocalRing.residue v.valuationSubring r = 0 ↔ v (r : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ← Valuation.mem_maximalIdeal_iff]

/-- The residue field contains `ZMod p`. -/
theorem exists_residue (hv : v (p : K) < 1) :
    ∃ i : ZMod p →+* IsLocalRing.ResidueField v.valuationSubring, ∀ n : ℤ,
      i (n : ZMod p) = IsLocalRing.residue _ (n : v.valuationSubring) := by
  have hp0 : IsLocalRing.residue v.valuationSubring (p : v.valuationSubring) = 0 := by
    rw [residue_eq_zero]; simpa using hv
  have : CharP (IsLocalRing.ResidueField v.valuationSubring) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using hp0)
  exact ⟨ZMod.castHom dvd_rfl _, fun n => by simp⟩

theorem X_pow_mul_inj {k : Type*} [Field k] {m n : ℕ} {u w : k[X]} (hu : u.eval 0 ≠ 0)
    (hw : w.eval 0 ≠ 0) (h : X ^ m * u = X ^ n * w) : m = n := by
  wlog hmn : m ≤ n generalizing m n u w
  · exact (this hw hu h.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, mul_assoc] at h
  have h1 := mul_left_cancel₀ (pow_ne_zero m X_ne_zero) h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rfl
  · rw [h1] at hu; simp [hd.ne'] at hu

open Classical in
theorem gauss_split (hv : v (p : K) < 1) (f : ℤ[X]) (a : K) (S : Finset K)
    (hprod : f.map (Int.castRingHom K) = C a * ∏ α ∈ S, (X - C α))
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    v a * ∏ α ∈ S, max 1 (v α) = 1 ∧
      (f.map (Int.castRingHom (ZMod p))).natDegree = (S.filter fun α => v α ≤ 1).card ∧
      ∀ (m : ℕ) (u : (ZMod p)[X]), f.map (Int.castRingHom (ZMod p)) = X ^ m * u → u.eval 0 ≠ 0 →
        (S.filter fun α => v α < 1).card = m := by
  set O := v.valuationSubring
  set κ := IsLocalRing.ResidueField O
  set res := IsLocalRing.residue O
  obtain ⟨i, hi⟩ := exists_residue (v := v) hv
  have hinv : ∀ α : K, ¬ v α ≤ 1 → v α⁻¹ < 1 := fun α h => by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 h)
  let lin : K → O[X] := fun α => if h : v α ≤ 1 then X - C (⟨α, h⟩ : O) else
    C (⟨α⁻¹, (hinv α h).le⟩ : O) * X - 1
  let μ : K → K := fun α => if v α ≤ 1 then 1 else α
  have hμ : ∀ α, v (μ α) = max 1 (v α) := fun α => by
    by_cases h : v α ≤ 1
    · simp [μ, h]
    · simp [μ, h, (not_le.1 h).le]
  have hlin : ∀ α, X - C α = C (μ α) * (lin α).map (algebraMap O K) := fun α => by
    by_cases h : v α ≤ 1
    · simp only [μ, lin, h, if_true, dif_pos, C_1, one_mul, Polynomial.map_sub, map_X, map_C]; rfl
    · have h0 : α ≠ 0 := fun h0 => h (by simp [h0])
      simp only [μ, lin, h, if_false, dif_neg, not_false_iff, Polynomial.map_sub, Polynomial.map_mul,
        map_X, map_C, Polynomial.map_one]
      change X - C α = C α * (C α⁻¹ * X - 1)
      rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h0, C_1, one_mul, mul_one]
  set q : O[X] := ∏ α ∈ S, lin α
  set c : K := a * ∏ α ∈ S, μ α
  have hfq : f.map (Int.castRingHom K) = C c * q.map (algebraMap O K) := by
    rw [hprod, Finset.prod_congr rfl fun α _ => hlin α, Finset.prod_mul_distrib, Polynomial.map_prod,
      C_mul, ← map_prod, mul_assoc]
  have hred : ∀ α, (lin α).map res = if h : v α ≤ 1 then X - C (res ⟨α, h⟩) else -1 := fun α => by
    by_cases h : v α ≤ 1
    · simp [lin, h]
    · simp only [lin, h, dif_neg, not_false_iff, Polynomial.map_sub, Polynomial.map_mul, map_X, map_C,
        Polynomial.map_one]
      rw [residue_eq_zero.2 (hinv α h)]; simp
  have hred0 : ∀ α, (lin α).map res ≠ 0 := fun α => by
    rw [hred]; split_ifs
    · exact X_sub_C_ne_zero _
    · simp
  have hq0 : q.map res ≠ 0 := by
    rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.2 fun α _ => hred0 α
  -- the content is integral
  have hc1 : v c ≤ 1 := by
    obtain ⟨j, hj⟩ : ∃ j, (q.map res).coeff j ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hq0 (Polynomial.ext (by simpa using hcon))
    rw [coeff_map, Ne, residue_eq_zero, not_lt] at hj
    have h1 := congrArg (fun P => v (P.coeff j)) hfq
    simp only [coeff_map, coeff_C_mul, map_mul] at h1
    have h2 : v ((q.coeff j : O) : K) = 1 := le_antisymm (q.coeff j).2 hj
    rw [show (algebraMap O K) (q.coeff j) = ((q.coeff j : O) : K) from rfl, h2, mul_one] at h1
    rw [← h1]; exact v_int_le v _
  have hfO : f.map (Int.castRingHom O) = C (⟨c, hc1⟩ : O) * q := by
    apply Polynomial.map_injective (algebraMap O K) Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_mul, map_C,
      show (algebraMap O K).comp (Int.castRingHom O) = Int.castRingHom K from RingHom.ext_int _ _]
    exact hfq
  have hfκ : (f.map (Int.castRingHom (ZMod p))).map i = C (res ⟨c, hc1⟩) * q.map res := by
    have h1 := congrArg (Polynomial.map res) hfO
    rw [Polynomial.map_map, Polynomial.map_mul, map_C] at h1
    rw [Polynomial.map_map, ← h1]
    congr 1
    exact RingHom.ext_int _ _
  have hc0 : res ⟨c, hc1⟩ ≠ 0 := fun h => by
    rw [h, C_0, zero_mul] at hfκ
    exact hf ((Polynomial.map_eq_zero i).1 hfκ)
  have hvc : v c = 1 := le_antisymm hc1 (not_lt.1 fun h => hc0 (residue_eq_zero.2 h))
  refine ⟨?_, ?_, fun m u hu hu0 => ?_⟩
  · rw [Finset.prod_congr rfl fun α _ => (hμ α).symm, ← map_prod, ← map_mul]; exact hvc
  · rw [← natDegree_map i, hfκ, natDegree_C_mul hc0, Polynomial.map_prod,
      natDegree_prod _ _ fun α _ => hred0 α, Finset.card_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hred]
    by_cases h : v α ≤ 1
    · simp [h]
    · simp [h]
  · set w : κ[X] := C (res ⟨c, hc1⟩) * ∏ α ∈ S.filter fun α => ¬ v α < 1, (lin α).map res
    have h1 : X ^ m * u.map i = X ^ (S.filter fun α => v α < 1).card * w := by
      have h2 : (f.map (Int.castRingHom (ZMod p))).map i = X ^ m * u.map i := by
        rw [hu]; simp
      rw [← h2, hfκ, Polynomial.map_prod,
        ← Finset.prod_filter_mul_prod_filter_not S (fun α => v α < 1), 
        Finset.prod_congr (g := fun _ => (X : κ[X])) rfl (fun α hα => by
          have h3 := (Finset.mem_filter.1 hα).2
          rw [hred, dif_pos h3.le, residue_eq_zero.2 h3]; simp), Finset.prod_const]
      ring
    refine (X_pow_mul_inj ?_ ?_ h1).symm
    · rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero]
      exact (map_ne_zero i).2 hu0
    · rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero hc0 (Finset.prod_ne_zero_iff.2 fun α hα => ?_)
      have h3 := (Finset.mem_filter.1 hα).2
      rw [hred]
      split_ifs with h
      · simp only [eval_sub, eval_X, eval_C, zero_sub, ne_eq, neg_eq_zero]
        rw [residue_eq_zero]; exact h3
      · simp

/-- A root with a simple nonzero residue is fixed by inertia. -/
theorem unram_fix (hv : v (p : K) < 1) (f : ℤ[X]) (a : K) (S : Finset K)
    (hprod : f.map (Int.castRingHom K) = C a * ∏ α ∈ S, (X - C α)) {n : ℕ} {R : (ZMod p)[X]}
    (hf : f.map (Int.castRingHom (ZMod p)) = X ^ n * R) (hR : R.Separable) {α β : K}
    (hα : α ∈ S) (hβ : β ∈ S) (hvα : v α = 1) (hlt : v (β - α) < 1) : β = α := by
  classical
  obtain ⟨i, hi⟩ := exists_residue (v := v) hv
  have hf0 : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [hf]; exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hR.ne_zero
  obtain ⟨hg, -, -⟩ := gauss_split hv f a S hprod hf0
  by_contra hne
  set r : v.valuationSubring := ⟨α, hvα.le⟩
  have hcoe : ∀ P : ℤ[X], (((P.map (Int.castRingHom v.valuationSubring)).eval r :
      v.valuationSubring) : K) = (P.map (Int.castRingHom K)).eval α := fun P => by
    have := Polynomial.hom_eval₂ P (Int.castRingHom v.valuationSubring)
      (algebraMap v.valuationSubring K) r
    rw [eval_map, eval_map]
    exact this.trans (congrArg (fun j => eval₂ j α P) (RingHom.ext_int _ _))
  have hev : ∀ P : ℤ[X], IsLocalRing.residue v.valuationSubring
      ((P.map (Int.castRingHom v.valuationSubring)).eval r) =
      ((P.map (Int.castRingHom (ZMod p))).map i).eval (IsLocalRing.residue _ r) := fun P => by
    have := Polynomial.hom_eval₂ P (Int.castRingHom v.valuationSubring)
      (IsLocalRing.residue v.valuationSubring) r
    rw [Polynomial.map_map, eval_map, eval_map]
    exact this.trans (congrArg (fun j => eval₂ j _ P) (RingHom.ext_int _ _))
  set z := IsLocalRing.residue v.valuationSubring r
  have hz : z ≠ 0 := fun h => by
    rw [residue_eq_zero] at h; exact h.ne hvα
  have h0 : ((X ^ n * R).map i).eval z = 0 := by
    rw [← hf, ← hev, residue_eq_zero, hcoe, hprod, eval_mul, eval_prod,
      Finset.prod_eq_zero hα (by simp)]
    simp
  have hR0 : (R.map i).eval z = 0 := by
    simpa [hz] using h0
  have hR1 : ((derivative R).map i).eval z ≠ 0 := by
    have h1 := hR.map (f := i)
    rw [← derivative_map]
    obtain ⟨A, B, hAB⟩ := h1
    intro h2
    have := congrArg (eval z) hAB
    simp only [eval_add, eval_mul, hR0, h2, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  have h1 : v (((derivative f).map (Int.castRingHom K)).eval α) = 1 := by
    rw [← hcoe]
    refine le_antisymm (Polynomial.eval r ((derivative f).map
      (Int.castRingHom v.valuationSubring))).2 (not_lt.1 fun h => ?_)
    rw [← residue_eq_zero, hev, ← derivative_map, hf, derivative_mul, Polynomial.map_add,
      Polynomial.map_mul, eval_add, eval_mul, hR0, mul_zero, zero_add, Polynomial.map_mul, eval_mul]
      at h
    refine mul_ne_zero ?_ hR1 h
    simpa using pow_ne_zero n hz
  have h2 : ((derivative f).map (Int.castRingHom K)).eval α = a * ∏ γ ∈ S.erase α, (α - γ) := by
    have h3 := Lagrange.eval_nodal_derivative_eval_node_eq (s := S) (v := id) hα
    rw [← derivative_map, hprod, derivative_C_mul, eval_mul, eval_C]
    congr 1
    simpa [Lagrange.nodal, eval_prod] using h3
  have hβE : β ∈ S.erase α := Finset.mem_erase.2 ⟨hne, hβ⟩
  have h3 : ∀ γ, v (α - γ) ≤ max 1 (v γ) := fun γ =>
    (v.map_sub _ _).trans (max_le_max hvα.le le_rfl)
  rw [h2, map_mul, map_prod, ← Finset.mul_prod_erase _ _ hβE] at h1
  rw [← Finset.mul_prod_erase _ _ hα, hvα, max_self, one_mul, ← Finset.mul_prod_erase _ _ hβE] at hg
  have ha : v a ≠ 0 := fun h => by rw [h, zero_mul] at hg; exact zero_ne_one hg
  have hP : (0 : ℤᵐ⁰) < ∏ γ ∈ (S.erase α).erase β, max 1 (v γ) :=
    zero_lt_iff.2 (Finset.prod_ne_zero_iff.2 fun γ _ =>
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
  have h4 : v (α - β) * ∏ γ ∈ (S.erase α).erase β, v (α - γ) <
      max 1 (v β) * ∏ γ ∈ (S.erase α).erase β, max 1 (v γ) := by
    refine (mul_le_mul' le_rfl (Finset.prod_le_prod' fun γ _ => h3 γ)).trans_lt
      (mul_lt_mul_of_pos_right ?_ hP)
    rw [Valuation.map_sub_swap]
    exact hlt.trans_le (le_max_left _ _)
  have h5 := mul_lt_mul_of_pos_left h4 (zero_lt_iff.2 ha)
  rw [h1, hg] at h5
  exact lt_irrefl _ h5

end CF.P33
