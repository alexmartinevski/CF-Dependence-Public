module

public import CF.P33.Tail
public import CF.P33.Symmetric
public import CF.P33.Irreducible


@[expose] public section

/-! # P33 · Proposition 3.1: the full symmetric source

The integral half `g` of the stationary factor `G` satisfies the local conditions at two and at
three for every member of the congruence class. -/

namespace CF.P33

open Finset Polynomial

variable {M : ℕ} {w : ℕ → ℕ}

/-- The integral half for natural weights. -/
noncomputable abbrev gN (w : ℕ → ℕ) (M : ℕ) : ℤ[X] := g (fun j => (w j : ℤ)) M

/-- The total weight. -/
def Sw (w : ℕ → ℕ) (M : ℕ) : ℕ := ∑ j ∈ range (M + 1), w j

theorem Cong.two_mul (h : Cong M w) : C 2 * gN w M = G (fun j => (w j : ℤ)) M :=
  two_mul_g (r := r M) fun j hj hr => by have := h.even j hj hr; omega

theorem Cong.two_coeff (h : Cong M w) (n : ℕ) :
    2 * (gN w M).coeff n = (G (fun j => (w j : ℤ)) M).coeff n := by
  rw [← h.two_mul, coeff_C_mul]

/-- The support of the odd weights: the total weight is odd. -/
theorem Cong.sum_odd (hM : 3 ≤ M) (h : Cong M w) : Sw w M % 2 = 1 := by
  obtain ⟨-, -, hr, -, -⟩ := r_facts hM
  have h1 : ∑ j ∈ (range (M + 1)).erase (r M), w j % 2 = 0 := sum_eq_zero fun j hj => by
    rw [mem_erase, mem_range] at hj
    exact h.even j (by omega) hj.1
  have h2 := Finset.sum_nat_mod ((range (M + 1)).erase (r M)) 2 w
  rw [h1] at h2
  rw [Sw, ← add_sum_erase _ _ (mem_range.2 (by omega : r M < M + 1))]
  have := h.one
  omega

theorem row_sum (M : ℕ) : (∑ i ∈ range (d M + 1), row M i) % 3 = 2 := by
  by_cases h2 : M % 3 = 2
  · simp [d, row, h2, sum_range_succ]
  by_cases h0 : M % 3 = 0 ∧ Even M
  · simp [d, row, h0, sum_range_succ]
  by_cases h1 : M % 3 = 1
  · simp [d, row, h1, sum_range_succ]
  · simp only [d, row, if_neg h2, if_neg h0, if_neg h1, sum_range_succ, sum_range_zero]
    norm_num

/-- The total weight modulo three. -/
theorem Cong.sum_three (hM : 3 ≤ M) (h : Cong M w) : Sw w M % 3 = 2 * T M % 3 := by
  obtain ⟨-, -, hd⟩ := d_facts hM
  have h1 : ∑ j ∈ range (a M), w j % 3 = 0 := sum_eq_zero fun j hj => h.head j (mem_range.1 hj)
  have h2 : ∑ i ∈ range (d M + 1), w (a M + i) % 3 =
      ∑ i ∈ range (d M + 1), T M * row M i % 3 := sum_congr rfl fun i hi =>
    h.tail i (by have := mem_range.1 hi; omega)
  have h3 := Finset.sum_nat_mod (range (a M)) 3 w
  have h4 := Finset.sum_nat_mod (range (d M + 1)) 3 fun i => w (a M + i)
  rw [h2, ← Finset.sum_nat_mod, ← mul_sum, Nat.mul_mod, row_sum] at h4
  rw [h1] at h3
  rw [Sw, show M + 1 = a M + (d M + 1) by omega, sum_range_add]
  omega

theorem coeff_G_zero' (w : ℕ → ℕ) (M : ℕ) : (G (fun j => (w j : ℤ)) M).coeff 0 =
    -((w 0 : ℤ) * ((Sw w M : ℕ) - w 0)) := by
  rw [coeff_G_zero, Sw]; push_cast; rfl

theorem coeff_G_top' (w : ℕ → ℕ) (hM : 1 ≤ M) : (G (fun j => (w j : ℤ)) M).coeff (2 * M - 1) =
    (M + 1) * (w M : ℤ) * ((Sw w M : ℕ) - w M) := by
  rw [coeff_G_top _ hM, Sw]; push_cast; rfl

/-- The constant coefficient at two. -/
theorem Cong.zero_two (hM : 3 ≤ M) (h : Cong M w) :
    ∃ c, (gN w M).coeff 0 = 2 * c ∧ ¬ (2 : ℤ) ∣ c := by
  have h1 := h.two_coeff 0
  rw [coeff_G_zero'] at h1
  have h2 := h.sum_odd hM
  obtain ⟨u, hu⟩ : ∃ u, w 0 = 4 * (2 * u + 1) := ⟨w 0 / 8, by have := h.zero; omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, ((Sw w M : ℕ) : ℤ) - w 0 = 2 * s + 1 :=
    ⟨(((Sw w M : ℕ) : ℤ) - w 0) / 2, by omega⟩
  rw [hs, hu] at h1
  push_cast at h1
  exact ⟨-((2 * u + 1) * (2 * s + 1)), by linarith, by
    rw [show -((2 * (u : ℤ) + 1) * (2 * s + 1)) = 2 * (-(2 * u * s + u + s) - 1) + 1 by ring]
    omega⟩

theorem not_three_dvd_mul {x y : ℤ} (hx : ¬ (3 : ℤ) ∣ x) (hy : ¬ (3 : ℤ) ∣ y) : ¬ (3 : ℤ) ∣ x * y :=
  fun h => (Int.prime_three.dvd_or_dvd h).elim hx hy

/-- The constant coefficient at three. -/
theorem Cong.zero_three (hM : 4 ≤ M) (h : Cong M w) :
    ∃ c, (gN w M).coeff 0 = 3 * c ∧ ¬ (3 : ℤ) ∣ c := by
  have h1 := h.two_coeff 0
  rw [coeff_G_zero'] at h1
  have h2 := h.sum_three (by omega)
  have h3 := h.zero3 hM
  obtain ⟨u, hu⟩ : ∃ u, w 0 = 3 * (3 * u + 1) := ⟨w 0 / 9, by omega⟩
  have h4 : ¬ (3 : ℤ) ∣ (3 * u + 1) * (((Sw w M : ℕ) : ℤ) - w 0) :=
    not_three_dvd_mul (by omega) (by have := T_mod_three M; omega)
  rw [hu] at h1 h4
  push_cast at h1 h4
  generalize hy : (3 * (u : ℤ) + 1) * (((Sw w M : ℕ) : ℤ) - 3 * (3 * u + 1)) = y at *
  have h5 : 2 * (gN w M).coeff 0 = -(3 * y) := by rw [h1, ← hy]; ring
  exact ⟨(gN w M).coeff 0 / 3, by omega, by omega⟩

/-- The leading coefficient of the integral half. -/
theorem Cong.two_top (hM : 3 ≤ M) (h : Cong M w) : 2 * (gN w M).coeff (2 * M - 1) =
    (M + 1) * (w M : ℤ) * ((Sw w M : ℕ) - w M) := by
  rw [h.two_coeff, coeff_G_top' _ (by omega)]

theorem Cong.sub_odd (hM : 3 ≤ M) (h : Cong M w) :
    ∃ s : ℤ, ((Sw w M : ℕ) : ℤ) - w M = 2 * s + 1 := by
  have h2 := h.sum_odd hM
  have h3 := h.even M le_rfl (by have := r_facts hM; omega)
  exact ⟨(((Sw w M : ℕ) : ℤ) - w M) / 2, by omega⟩

theorem Cong.natDegree (hM : 3 ≤ M) (h : Cong M w) : (gN w M).natDegree = 2 * M - 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero fun h0 => ?_)
  · have h1 := natDegree_G_le (fun j => (w j : ℤ)) M
    rwa [← h.two_mul, natDegree_C_mul (by norm_num)] at h1
  · have h1 := h.two_top hM
    obtain ⟨s, hs⟩ := h.sub_odd hM
    have h2 := h.pos M le_rfl
    rw [h0, hs, mul_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4 <;> omega
    · omega

theorem odd_mul' {x y : ℤ} (hx : ¬ (2 : ℤ) ∣ x) (hy : ¬ (2 : ℤ) ∣ y) : ¬ (2 : ℤ) ∣ x * y :=
  fun h => (Int.prime_two.dvd_or_dvd h).elim hx hy

theorem Cong.lead_even (hM : 3 ≤ M) (he : Even M) (h : Cong M w) :
    ∃ c, (gN w M).leadingCoeff = 2 * c ∧ ¬ (2 : ℤ) ∣ c := by
  obtain ⟨s, hs⟩ := h.sub_odd hM
  obtain ⟨u, hu, hu'⟩ := h.top
  have h1 := h.two_top hM
  rw [hs, hu, T_even he] at h1
  rw [leadingCoeff, h.natDegree hM]
  refine ⟨(M + 1) * u * (2 * s + 1), ?_, odd_mul' (odd_mul' ?_ (by omega)) (by omega)⟩
  · push_cast at h1; linarith
  · obtain ⟨k, rfl⟩ := he; push_cast; omega

theorem Cong.lead_odd (hM : 3 ≤ M) (ho : Odd M) (h : Cong M w) :
    ∃ c, (gN w M).leadingCoeff = 2 ^ (2 * e M - 1) * c ∧ ¬ (2 : ℤ) ∣ c ∧
      (2 : ℤ) ^ e M ∣ (gN w M).coeff (2 * M - 2) := by
  obtain ⟨s, hs⟩ := h.sub_odd hM
  obtain ⟨u, hu, hu'⟩ := h.top
  obtain ⟨c, hc, hc'⟩ := T_odd ho
  have h1 := h.two_top hM
  have hc2 : (M : ℤ) + 1 = T M * c := by exact_mod_cast hc
  have he := e_pos (M := M)
  have hT : (T M : ℤ) = 2 ^ e M := by rw [T]; push_cast; rfl
  have hpow : (2 : ℤ) ^ e M * 2 ^ e M = 2 * 2 ^ (2 * e M - 1) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have h4 : (gN w M).coeff (2 * M - 1) = 2 ^ (2 * e M - 1) * (c * u * (2 * s + 1)) := by
    rw [hs, hu, hc2] at h1
    push_cast at h1
    rw [hT] at h1
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination h1 + (c * u * (2 * s + 1) : ℤ) * hpow
  refine ⟨c * u * (2 * s + 1), ?_, odd_mul' (odd_mul' (by omega) (by omega)) (by omega), ?_⟩
  · rw [leadingCoeff, h.natDegree hM, h4]
  · have h5 := h.two_coeff (2 * M - 2)
    rw [coeff_G_next _ (by omega), ← h.two_coeff] at h5
    obtain ⟨v, hv⟩ : ∃ v, w (M - 1) = 2 * v := ⟨w (M - 1) / 2, by
      have := h.next
      rw [show r M + 1 = M - 1 by have := (r_facts hM).2.2.2.1 ho; omega] at this
      omega⟩
    have h6 : (gN w M).coeff (2 * M - 2) =
        (gN w M).coeff (2 * M - 1) - 2 ^ e M * ((2 * M + 1) * u * v) := by
      rw [hv, hu] at h5
      push_cast at h5
      rw [hT] at h5
      linarith
    rw [h6, h4]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) ⟨_, rfl⟩

/-- Reduction modulo two: only the pair `(r, r+1)` survives. -/
theorem Cong.map_two (hM : 3 ≤ M) (h : Cong M w) :
    (gN w M).map (Int.castRingHom (ZMod 2)) = X ^ (2 * r M + 1) := by
  obtain ⟨hr1, hr2, hr3, -, -⟩ := r_facts hM
  have two : (2 : (ZMod 2)[X]) = 0 := by
    have h := map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2
    rw [← h, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, C_0]
  have hodd : ∀ i j, Odd i → Odd j → P (ZMod 2) i j = 0 := by
    rintro i j ⟨k, rfl⟩ ⟨l, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [P]
    push_cast
    rw [show (2 * (l : ZMod 2) + 1 + 1) = 2 * (l + 1) by ring,
      show (2 * (k : ZMod 2) + 1 + 1) = 2 * (k + 1) by ring, h2]
    simp
  have key : ∀ j ∈ range (M + 1), ∀ i ∈ range j, ¬ (j = r M + 1 ∧ i = r M) →
      C (((w i : ℤ) * w j / 2 : ℤ) : ZMod 2) * P (ZMod 2) i j = 0 := by
    intro j hj i hi hij
    rw [mem_range] at hi hj
    have hz : ∀ x y : ℤ, 4 ∣ x * y → C ((x * y / 2 : ℤ) : ZMod 2) * P (ZMod 2) i j = 0 := by
      intro x y hxy
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by omega), C_0, zero_mul]
    have four : ∀ l ≤ M, l ≠ r M + 1 → Even l → (4 : ℤ) ∣ w l := fun l h1 h2 h3 => by
      have := h.four l h1 h2 h3; omega
    by_cases hir : i = r M
    · rcases Nat.even_or_odd j with hj2 | hj2
      · exact hz _ _ (dvd_mul_of_dvd_right (four j (by omega) (fun h => hij ⟨h, hir⟩) hj2) _)
      · rw [hodd i j (hir ▸ hr1) hj2, mul_zero]
    by_cases hjr : j = r M
    · rcases Nat.even_or_odd i with hi2 | hi2
      · exact hz _ _ (dvd_mul_of_dvd_left (four i (by omega) (by omega) hi2) _)
      · rw [hodd i j hi2 (hjr ▸ hr1), mul_zero]
    · obtain ⟨x, hx⟩ : (2 : ℤ) ∣ w i := by have := h.even i (by omega) hir; omega
      obtain ⟨y, hy⟩ : (2 : ℤ) ∣ w j := by have := h.even j (by omega) hjr; omega
      exact hz _ _ ⟨x * y, by rw [hx, hy]; ring⟩
  have hmap : (gN w M).map (Int.castRingHom (ZMod 2)) = ∑ j ∈ range (M + 1), ∑ i ∈ range j,
      C (((w i : ℤ) * w j / 2 : ℤ) : ZMod 2) * P (ZMod 2) i j := by
    simp only [gN, g, Polynomial.map_sum, Polynomial.map_mul, P_map, map_C]
    rfl
  rw [hmap, sum_eq_single (r M + 1), sum_eq_single (r M)]
  · obtain ⟨x, hx⟩ : ∃ x : ℤ, (w (r M) : ℤ) = 2 * x + 1 :=
      ⟨(w (r M) : ℤ) / 2, by have := h.one; omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℤ, (w (r M + 1) : ℤ) = 2 * (2 * y + 1) :=
      ⟨(w (r M + 1) : ℤ) / 4, by have := h.next; omega⟩
    have h1 : (w (r M) : ℤ) * w (r M + 1) / 2 = 2 * (2 * x * y + x + y) + 1 := by
      rw [hx, hy, show (2 * x + 1) * (2 * (2 * y + 1)) = 2 * (2 * (2 * x * y + x + y) + 1) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    obtain ⟨k, hk⟩ := hr1
    rw [h1, P, hk, show 2 * k + 1 + 1 - (2 * k + 1) = 1 by omega]
    have hc2 : C (2 : ZMod 2) = 2 := map_ofNat C 2
    simp
    simp only [hc2]
    linear_combination (X ^ (2 * (2 * k + 1)) * ((2 * (x : (ZMod 2)[X]) * y + x + y) *
      ((2 * k + 1 + 1 + 1) * X - (2 * k + 1 + 1)) + (k + 1) * X - (k + 1))) * two
  · intro i hi hi'
    exact key _ (mem_range.2 (by omega)) i hi fun h => hi' h.2
  · intro h; exact absurd (mem_range.2 (by omega)) h
  · intro j hj hj'
    exact sum_eq_zero fun i hi => key j hj i hi fun h => hj' h.1
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- Reduction modulo three: only the tail survives. -/
theorem Cong.map_three (hM : 3 ≤ M) (h : Cong M w) :
    (gN w M).map (Int.castRingHom (ZMod 3)) = X ^ (2 * a M) * Rt M := by
  obtain ⟨-, -, hd⟩ := d_facts hM
  have h3 := three_eq_zero (ZMod 3)[X]
  have hcast : ∀ x y : ℕ, x % 3 = y % 3 → (x : ZMod 3) = y := fun x y hxy =>
    (ZMod.natCast_eq_natCast_iff _ _ 3).2 hxy
  have hG : (G (fun j => (w j : ℤ)) M).map (Int.castRingHom (ZMod 3)) =
      -(X ^ (2 * a M) * Rt M) := by
    rw [G_map, ← tail_sum hM, G, show M + 1 = a M + (d M + 1) by omega, sum_range_add,
      sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_, zero_add]
    · refine sum_congr rfl fun j hj => ?_
      rw [sum_range_add, sum_eq_zero fun i hi => ?_, zero_add]
      · refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi hj
        congr 2
        have hT : (T M : ZMod 3) * T M = 1 := by
          have h1 : T M * T M % 3 = 1 % 3 := by
            rw [Nat.mul_mod]; rcases T_mod_three M with h | h <;> rw [h]
          have := hcast _ _ h1
          push_cast at this; exact this
        have h1 := hcast _ _ (h.tail i (by omega))
        have h2 := hcast _ _ (h.tail j (by omega))
        push_cast at h1 h2
        simp only [eq_intCast, Int.cast_natCast, h1, h2]
        linear_combination (row M i * row M j : ZMod 3) * hT
      · have h1 := hcast _ 0 (h.head i (mem_range.1 hi))
        simp [h1]
    · have h1 := hcast _ 0 (h.head j (mem_range.1 hj))
      simp [h1]
  rw [← h.two_mul, Polynomial.map_mul, map_C] at hG
  have h2 : C ((Int.castRingHom (ZMod 3)) 2) = (2 : (ZMod 3)[X]) := by
    rw [map_ofNat, map_ofNat]
  rw [h2] at hG
  linear_combination -hG + (gN w M).map (Int.castRingHom (ZMod 3)) * h3

theorem a_mod {M : ℕ} (hM : 3 ≤ M) (h : M % 3 = 2 ∨ M % 3 = 1 ∨ Even M) : a M % 3 = 1 := by
  unfold a d
  split_ifs with h1 h2
  · omega
  · have := h2.1; omega
  · have h3 : M % 3 = 1 := by
      rcases h with h | h | h
      · exact absurd h h1
      · exact h
      · have : M % 3 ≠ 0 := fun h0 => h2 ⟨h0, h⟩
        omega
    omega

theorem Rt_eval (M : ℕ) : (Rt M).eval 0 ≠ 0 := by
  unfold Rt; split_ifs <;> simp

theorem Rt_facts (M : ℕ) : (Rt M).Separable ∧ 2 * d M ≤ (Rt M).natDegree + 2 ∧
    (d M = 3 → Irreducible (Rt M) ∧ (Rt M).natDegree = 5) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have da : (X ^ 5 + X ^ 4 - 1 : (ZMod 3)[X]).natDegree = 5 := by compute_degree!
  have db : (-X ^ 5 + X + 1 : (ZMod 3)[X]).natDegree = 5 := by compute_degree!
  have dc : (-(1 + X + X ^ 2 + X ^ 3) : (ZMod 3)[X]).natDegree = 3 := by
    rw [natDegree_neg]; compute_degree!
  unfold Rt d
  split_ifs
  · refine ⟨?_, by omega, by omega⟩
    rw [show (-1 : (ZMod 3)[X]) = C (-1) by simp]
    exact (separable_C _).2 isUnit_one.neg
  · exact ⟨separable_cubic, by omega, by omega⟩
  · exact ⟨PerfectField.separable_of_irreducible quintic_a, by omega, fun _ => ⟨quintic_a, da⟩⟩
  · exact ⟨PerfectField.separable_of_irreducible quintic_b, by omega, fun _ => ⟨quintic_b, db⟩⟩

/-- The degree of the cluster at infinity. -/
def kk (M : ℕ) : ℕ := if Odd M then 2 else 4

theorem r_kk (hM : 3 ≤ M) : 2 * r M + 1 + kk M = 2 * M - 1 := by
  obtain ⟨-, -, -, h1, h2⟩ := r_facts hM
  unfold kk; split_ifs with h
  · have := h1 h; omega
  · have := h2 (Nat.not_odd_iff_even.1 h); omega

theorem Cong.lead (hM : 3 ≤ M) (h : Cong M w) :
    (kk M = 4 ∧ ∃ c, (gN w M).leadingCoeff = 2 * c ∧ ¬ (2 : ℤ) ∣ c) ∨
      (kk M = 2 ∧ ∃ e c, 1 ≤ e ∧ (gN w M).leadingCoeff = 2 ^ (2 * e - 1) * c ∧ ¬ (2 : ℤ) ∣ c ∧
        (2 : ℤ) ^ e ∣ (gN w M).coeff (2 * r M + 1 + 1)) := by
  rcases Nat.even_or_odd M with he | ho
  · exact Or.inl ⟨if_neg (Nat.not_odd_iff_even.2 he), h.lead_even hM he⟩
  · obtain ⟨c, h1, h2, h3⟩ := h.lead_odd hM ho
    refine Or.inr ⟨if_pos ho, e M, c, e_pos, h1, h2, ?_⟩
    rwa [show 2 * r M + 1 + 1 = 2 * M - 2 by have := (r_facts hM).2.2.2.1 ho; omega]

theorem Cong.localData (hM : 3 ≤ M) (h : Cong M w) :
    LocalData (gN w M) (2 * r M + 1) (kk M) where
  odd := ⟨r M, rfl⟩
  deg := by rw [h.natDegree hM, r_kk hM]
  two := h.map_two hM
  two0 := h.zero_two hM
  lead := h.lead hM
  three := fun hk => by
    have he : Even M := by
      by_contra ho; rw [kk, if_pos (Nat.not_even_iff_odd.1 ho)] at hk; omega
    obtain ⟨hd1, hd2, hd3⟩ := d_facts hM
    have h4 : 4 ≤ M := by obtain ⟨k, rfl⟩ := he; omega
    have ha := a_mod hM (Or.inr (Or.inr he))
    obtain ⟨hs, hdeg, -⟩ := Rt_facts M
    have hr := (r_facts hM).2.2.2.2 he
    refine ⟨2 * a M, Rt M, by omega, ⟨a M, by ring⟩, by omega, ?_, h.map_three hM, hs, Rt_eval M,
      by rw [hk]; omega, h.zero_three h4⟩
    obtain ⟨k, hk'⟩ := he
    omega

theorem Cong.threeData (hM : 3 ≤ M) (h : Cong M w) :
    ThreeData (gN w M) (2 * r M + 1) (kk M) := by
  obtain ⟨hd1, hd2, hd3⟩ := d_facts hM
  obtain ⟨-, -, h5⟩ := Rt_facts M
  have hrk := r_kk hM
  refine ⟨2 * a M, Rt M, h.map_three hM, Rt_eval M, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (a M) with h0 | h0
    · exact Or.inl (by omega)
    · exact Or.inr (h.zero_three (by have := (a_zero_iff hM).not.1 (by omega); omega))
  · by_cases h1 : d M = 1
    · exact Or.inl (by omega)
    by_cases h2 : d M = 2
    · have he : M % 3 = 0 ∧ Even M := by
        by_contra h4
        unfold d at h1 h2
        rw [if_neg h4] at h1 h2
        split_ifs at h1 h2 <;> omega
      have hr := (r_facts hM).2.2.2.2 he.2
      obtain ⟨k, hk⟩ := he.2
      exact Or.inr (Or.inl ⟨by omega, if_neg (Nat.not_odd_iff_even.2 he.2), by omega⟩)
    · obtain ⟨h6, h7⟩ := h5 (by omega)
      obtain ⟨-, -, -, h8, h9⟩ := r_facts hM
      refine Or.inr (Or.inr ⟨h6, h7, by omega, ?_⟩)
      rcases Nat.even_or_odd M with he | ho
      · have := h9 he; have := Nat.even_iff.1 he; omega
      · have := h8 ho; have := Nat.odd_iff.1 ho; omega

/-- **Proposition 3.1**, irreducibility. -/
theorem Cong.irreducible (hM : 3 ≤ M) (h : Cong M w) :
    Irreducible ((gN w M).map (Int.castRingHom ℚ)) := by
  have hr := (r_facts hM).2.1
  exact irreducible_of_local (by omega) (by rw [h.natDegree hM, r_kk hM]) (h.map_two hM)
    (h.zero_two hM) (h.lead hM) (h.threeData hM)

end CF.P33
