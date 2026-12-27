import CF.P33.BaseCost
import CF.P33.Denominator
import CF.P33.Envelope
import CF.P33.Example
import CF.P33.Field
import CF.P33.Independence
import CF.P33.Inertia
import CF.P33.InertiaLemma
import CF.P33.InertiaQ
import CF.P33.Irreducible
import CF.P33.Local
import CF.P33.Main
import CF.P33.Model
import CF.P33.Modulus
import CF.P33.Optimal
import CF.P33.PairPoly
import CF.P33.Perm
import CF.P33.Residue
import CF.P33.Response
import CF.P33.Side
import CF.P33.Source
import CF.P33.Symmetric
import CF.P33.Tail
import CF.P33.Variance
import CF.P33.Weights

/-!
Independent checks for the text of P33 E3 R9. The original downstream proof is integrated with explicit imports
of the unchanged R1 modules.
-/

namespace CF.P33.R9

open Finset

/-- All parameter vectors attaining the minimum denominator in the class, on its support. -/
theorem minimizing_parameters {M : ℕ} (hM : 3 ≤ M) (z : ℕ → ℕ) :
    denom M (pw (fun j => b M j + Lstep M * z j) M) = Sb M ↔
      ∃ t : ℕ, ∀ j ≤ M, z j = t * b M j := by
  rw [(denom_class hM z).2]
  let w := fun j => b M j + Lstep M * z j
  let S := ∑ j ∈ range (M + 1), w j
  constructor
  · intro h
    have hS : 0 < S := sum_pos (fun j hj =>
      (cong_class hM z).pos j (by have := mem_range.1 hj; omega)) (by simp)
    have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    have hB : (Sb M : ℝ) ≠ 0 := by exact_mod_cast (Sb_pos hM).ne'
    have hw (j : ℕ) (hj : j ≤ M) : w j * Sb M = b M j * S := by
      have h₁ : (w j : ℝ) / S = (b M j : ℝ) / Sb M := h j hj
      exact_mod_cast (div_eq_div_iff hS' hB).mp h₁
    have hz (j : ℕ) (hj : j ≤ M) : z j * b M M = z M * b M j := by
      have h₂ : w j * b M M = w M * b M j := by
        apply Nat.mul_right_cancel (Sb_pos hM)
        rw [mul_right_comm _ _ (Sb M), hw j hj, mul_right_comm (w M) _ (Sb M), hw M le_rfl]
        ring
      have hL : 0 < Lstep M := by unfold Lstep; omega
      apply Nat.mul_left_cancel hL
      apply Nat.add_left_cancel (n := b M j * b M M)
      calc
        _ = w j * b M M := by unfold w; ring
        _ = w M * b M j := h₂
        _ = _ := by unfold w; ring
    have hlast := b_last (M := M) (by omega)
    have ho : Odd (b M (r M)) := by
      apply Nat.odd_iff.mpr
      simpa only [mul_zero, add_zero] using (cong_class hM fun _ => 0).one
    have hcop : Nat.Coprime (b M M) (b M (r M)) := by
      rw [hlast, T]
      exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
    have hr := (r_facts hM).2.2.1
    obtain ⟨t, ht⟩ : b M M ∣ z M := hcop.dvd_of_dvd_mul_right
      ⟨z (r M), by rw [← hz (r M) (by omega), mul_comm]⟩
    refine ⟨t, fun j hj => ?_⟩
    apply Nat.mul_right_cancel (m := b M M) (by rw [hlast, T]; positivity)
    rw [hz j hj, ht]
    ring
  · rintro ⟨t, ht⟩ j hj
    let c := 1 + Lstep M * t
    have hc : (c : ℝ) ≠ 0 := by unfold c; positivity
    have hw (i : ℕ) (hi : i ≤ M) : w i = c * b M i := by
      unfold w c
      rw [ht i hi]
      ring
    have hS : S = c * Sb M := by
      unfold S Sb
      rw [mul_sum]
      exact sum_congr rfl fun i hi => hw i (Nat.le_of_lt_succ (mem_range.mp hi))
    show (w j : ℝ) / S = (b M j : ℝ) / Sb M
    rw [hw j hj, hS, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_left _ _ hc

end CF.P33.R9

namespace CF.P33.R9

open Polynomial WithZero

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

open Classical in
noncomputable def localSide (f : F[X]) (v : Valuation K ℤᵐ⁰) (ℓ s : ℕ) (h : ℤ) : Multiset K :=
  (f.aroots K).filter fun x => v x ^ s = v (ℓ : K) ^ h

/-- Lemma 4.1 over any coefficient field given the inertial valuation data
and the root count for the side. Adapted from CF.P33.inertia_length.
This does not construct an inertia group over a local splitting field. -/
theorem inertia_over_base (f : F[X]) (v : Valuation K ℤᵐ⁰) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (I : Subgroup (K ≃ₐ[F] K)) [Finite I] (H : Inert I v (ℓ : K)) {s : ℕ} {h : ℤ} (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h)
    (hcard : (localSide f v ℓ s h).card = s) :
    (localSide f v ℓ s h).Nodup ∧
    (∀ x ∈ localSide f v ℓ s h, ∀ y ∈ localSide f v ℓ s h, ∃ σ : I, σ • x = y) ∧
    (¬ ℓ ∣ s → ∃ σ : I,
      (∀ τ : I, ∃ k : ℤ, ∀ y ∈ localSide f v ℓ s h, τ • y = σ ^ k • y) ∧
      ∀ x ∈ localSide f v ℓ s h, ∀ y ∈ localSide f v ℓ s h, ∃ k : ℤ, σ ^ k • x = y) := by
  classical
  set A := localSide f v ℓ s h with hA
  have hmem : ∀ x, x ∈ A.toFinset ↔ x ∈ f.aroots K ∧
      v x ^ s = v (ℓ : K) ^ h := fun x => by
    rw [Multiset.mem_toFinset, hA, localSide, Multiset.mem_filter]
  have hS : ∀ (σ : I), ∀ x ∈ A.toFinset, σ • x ∈ A.toFinset := by
    intro σ x hx
    rw [hmem] at hx ⊢
    refine ⟨?_, by rw [H.inv]; exact hx.2⟩
    rw [mem_aroots] at hx ⊢
    refine ⟨hx.1.1, ?_⟩
    have h1 := aeval_algHom_apply ((σ : K ≃ₐ[F] K) : K →ₐ[F] K) x f
    rw [hx.1.2, map_zero] at h1
    exact h1
  obtain ⟨x, hx⟩ : ∃ x, x ∈ A.toFinset := by
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < A.card)
    exact ⟨x, Multiset.mem_toFinset.2 hx⟩
  have hle : A.toFinset.card ≤ s := (Multiset.toFinset_card_le A).trans hcard.le
  have hv : ∀ y ∈ A.toFinset, v y ^ s = v (ℓ : K) ^ h :=
    fun y hy => ((hmem y).1 hy).2
  obtain ⟨h1, -⟩ := H.single_orbit A.toFinset hS hs hsh hv hle hx
  have horb : ∀ x ∈ A, ∀ y ∈ A, ∃ σ : I, σ • x = y := fun x hx y hy =>
    (H.single_orbit A.toFinset hS hs hsh hv hle (Multiset.mem_toFinset.2 hx)).2 y
      (Multiset.mem_toFinset.2 hy)
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.1 (h1.trans hcard.symm), horb, fun hℓs => ?_⟩
  have htame : v (s : K) = 1 := by
    have := v_int_eq_one (p := ℓ) H.lt (n := (s : ℤ)) (by exact_mod_cast hℓs)
    simpa using this
  obtain ⟨σ, hσ⟩ := H.tame_cyclic A.toFinset hS hs hsh hv h1 htame
  refine ⟨σ, fun τ => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨k, hk⟩ := hσ τ
    exact ⟨k, fun y hy => hk y (Multiset.mem_toFinset.2 hy)⟩
  · obtain ⟨τ, hτ⟩ := horb x hx y hy
    obtain ⟨k, hk⟩ := hσ τ
    exact ⟨k, by rw [← hk x (Multiset.mem_toFinset.2 hx), hτ]⟩

end CF.P33.R9

namespace CF.P33.R9
open Finset

/-- The two independent sign choices at the unique maximizing profile point. -/
theorem four_pairs {M : ℕ} {p : ℕ → ℝ} (hp : Law M p) (hn : Nonconst M p)
    (hu : ∃! u : ℝ, u ∈ Set.Icc 0 1 ∧ H M p u = D M p) :
    ∃ r : ℝ, 0 < r ∧ ∃ S : Finset (ℝ × ℝ), S.card = 4 ∧
      (∀ t, t ∈ S ↔ (t.1 = r ∨ t.1 = -r) ∧ (t.2 = r ∨ t.2 = -r)) ∧
      ∀ t, t ∈ S ↔ ‖Delta (mixture M p) t‖ = D₂ (mixture M p) := by
  classical
  obtain ⟨u, ⟨⟨h0, h1⟩, hm⟩, uniq⟩ := hu
  obtain ⟨hu0, hu1⟩ := max_interior hp hn h0 h1 hm
  let r := Real.sqrt (-2 * Real.log u)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num)
    (Real.log_neg hu0 hu1))
  let s : Finset ℝ := {r, -r}
  have hs : s.card = 2 := card_pair (by linarith : r ≠ -r)
  have hmem (x : ℝ) : x ∈ s ↔ |x| = r := by
    simp only [s, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp [abs_of_pos hr]
    · intro hx
      rcases le_total 0 x with h | h
      · exact Or.inl ((abs_of_nonneg h).symm.trans hx)
      · exact Or.inr (by rw [abs_of_nonpos h] at hx; linarith)
  refine ⟨r, hr, s ×ˢ s, by simp [card_product, hs], ?_, ?_⟩
  · intro t
    simp only [mem_product, s, mem_insert, mem_singleton]
  · intro t
    rw [mem_product, hmem, hmem, maximizing_pairs hp hn]
    constructor
    · exact fun Ht => ⟨u, hu0, hu1, hm, Ht⟩
    · rintro ⟨v, hv, hv1, hv2, ht⟩
      have hvu : v = u := uniq v ⟨⟨hv.le, hv1.le⟩, hv2⟩
      subst v
      exact ht

end CF.P33.R9

namespace CF.P33.R9

open Polynomial

/-- Reduction modulo two represented by an integer numerator and an odd denominator. -/
def ReducesAtTwo (f : ℚ[X]) (f₂ : (ZMod 2)[X]) : Prop :=
  ∃ (d : ℤ) (P : ℤ[X]), ¬ (2 : ℤ) ∣ d ∧
    P.map (Int.castRingHom ℚ) = C (d : ℚ) * f ∧ P.map (Int.castRingHom (ZMod 2)) = f₂

/-- The residue formula for every integral scaling of a rational observation. -/
theorem scaled_residue {E : Type*} [Field E] [Algebra ℚ E] {g R : ℚ[X]}
    {m : ℕ} (hm : 0 < m) (hirr : Irreducible g) (hg : ReducesAtTwo g (X ^ m))
    (hg0 : g.eval 0 ≠ 0) {a₀ ρ : ℤ} (ha₀ : ¬ (2 : ℤ) ∣ a₀)
    (hρ : (derivative g).eval 0 / g.eval 0 = (ρ : ℚ) / a₀)
    (hdeg : R.natDegree ≤ g.natDegree + 3)
    (h0 : R.eval 0 = 0) (h0' : (derivative R).eval 0 = 0)
    (h1 : R.eval 1 = 0) (h1' : (derivative R).eval 1 = 0)
    {α : E} (hα : aeval α g = 0)
    (hR : ∃ c : ℚ, aeval α R = algebraMap ℚ E c)
    (k : ℤ) {P₂ : (ZMod 2)[X]} (hP₂ : ReducesAtTwo (C ((2 : ℚ) ^ (-k)) * R) P₂) :
    ∃ A : ZMod 2, P₂ = X ^ m * ((1 + X) ^ 2 * (C A + C ((ρ : ZMod 2) * A) * X)) := by
  obtain ⟨a, G, ha, hG, hG₂⟩ := hg
  obtain ⟨d, P, _, hP, rfl⟩ := hP₂
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have ha₀' : (a₀ : ℚ) ≠ 0 := by exact_mod_cast (show a₀ ≠ 0 by omega)
  have coeff_one (f : ℤ[X]) : f.coeff 1 = (derivative f).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  have hG0 : (G.coeff 0 : ℚ) = (a : ℚ) * g.eval 0 := by
    rw [coeff_zero_eq_eval_zero, ← eq_intCast (Int.castRingHom ℚ), ← eval_zero_map, hG, eval_C_mul]
  have hG1 : (G.coeff 1 : ℚ) = (a : ℚ) * (derivative g).eval 0 := by
    rw [coeff_one, ← eq_intCast (Int.castRingHom ℚ), ← eval_zero_map, ← derivative_map, hG,
      derivative_C_mul, eval_C_mul]
  have hG0' : G.coeff 0 ≠ 0 := by
    exact_mod_cast (show (G.coeff 0 : ℚ) ≠ 0 by rw [hG0]; exact mul_ne_zero ha' hg0)
  have hGρ : a₀ * G.coeff 1 = ρ * G.coeff 0 := by
    have hh := (div_eq_div_iff hg0 ha₀').mp hρ
    apply (Int.castRingHom ℚ).injective_int
    simp only [map_mul, eq_intCast, hG0, hG1]
    linear_combination (a : ℚ) * hh
  have hflat : Flat P := by
    constructor
    · apply (Int.castRingHom ℚ).injective_int
      rw [coeff_zero_eq_eval_zero, ← eval_zero_map, hP, eval_C_mul, eval_C_mul, h0]
      simp
    · apply (Int.castRingHom ℚ).injective_int
      rw [coeff_one, ← eval_zero_map, ← derivative_map, hP, derivative_C_mul,
        derivative_C_mul, eval_C_mul, eval_C_mul, h0']
      simp
    · apply (Int.castRingHom ℚ).injective_int
      rw [← eval_one_map, hP, eval_C_mul, eval_C_mul, h1]
      simp
    · apply (Int.castRingHom ℚ).injective_int
      rw [← eval_one_map, ← derivative_map, hP, derivative_C_mul,
        derivative_C_mul, eval_C_mul, eval_C_mul, h1']
      simp
  refine residue hm ?_ hG₂ hG0' ha₀ hGρ ?_ hflat (α := α) ?_ ?_
  · rw [hG, irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha'))]
    exact hirr
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int P,
      ← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int G, hG, hP, natDegree_C_mul ha']
    exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans hdeg)
  · rw [hG, map_mul, hα, mul_zero]
  · obtain ⟨c, hc⟩ := hR
    refine ⟨d * ((2 : ℚ) ^ (-k) * c), ?_⟩
    rw [hP, map_mul, map_mul, aeval_C, aeval_C, hc, map_mul, map_mul]

end CF.P33.R9

namespace CF.P33.R9

open Polynomial

/-- At odd m the odd coefficients determine whether the whole reduction vanishes. -/
theorem odd_part {P : (ZMod 2)[X]} {m : ℕ} (hm : Odd m) {A r : ZMod 2}
    (h : P = X ^ m * ((1 + X) ^ 2 * (C A + C (r * A) * X))) :
    P = 0 ∨ ∀ j : ℕ, Odd j → P.coeff j = (if j = m ∨ j = m + 2 then 1 else 0) := by
  have ha : A = 0 ∨ A = 1 := by
    have := ZMod.val_lt A
    have hv : A.val = 0 ∨ A.val = 1 := by omega
    rw [← ZMod.natCast_zmod_val A]
    rcases hv with hv | hv <;> simp [hv]
  rcases ha with ha | ha
  · left
    simp [h, ha]
  right
  have two : (2 : (ZMod 2)[X]) = 0 := by
    have h₂ := map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2
    rw [← h₂, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, C_0]
  have h₁ : P = C A * X ^ m + C (r * A) * X ^ (m + 1) +
      C A * X ^ (m + 2) + C (r * A) * X ^ (m + 3) := by
    rw [h]
    linear_combination (X ^ (m + 1) * (C A + C (r * A) * X)) * two
  intro j hj
  have h₂ : P.coeff j = (if j = m then A else 0) + (if j = m + 1 then r * A else 0) +
      (if j = m + 2 then A else 0) + (if j = m + 3 then r * A else 0) := by
    rw [h₁]
    simp only [coeff_add, coeff_C_mul_X_pow]
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hj
  rw [h₂, ha]
  split_ifs <;> first | omega | simp

end CF.P33.R9

namespace CF.P33.R9

open Finset

/-- Lemma 7.1 on any finite set, including the refined bound for a positive
distance at most one half. The probability hypothesis supplies a point
of the index set, so no additional nonemptiness assumption is needed. -/
theorem variance_finite {ι : Type*} [Fintype ι] (p q Y : ι → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (h0 : ∀ x, 0 ≤ Y x) (h1 : ∀ x, Y x ≤ 1) :
    let V := fun w : ι → ℝ => (∑ x, w x * Y x ^ 2) - (∑ x, w x * Y x) ^ 2
    let τ := (∑ x, |p x - q x|) / 2
    |V p - V q| ≤ beta τ ∧
      (0 < τ → τ ≤ 1 / 2 →
        let r := (∑ x, min (p x) (q x) * Y x) / ∑ x, min (p x) (q x)
        |V p - V q| ≤ τ * (1 - τ) * (1 - 2 * r * (1 - r))) := by
  obtain ⟨x₀, _, _⟩ := exists_ne_zero_of_sum_ne_zero (hp1.trans_ne one_ne_zero)
  let e := (Fintype.equivFin ι).symm
  let M := Fintype.card ι - 1
  let i : ℕ → ι := fun n => if h : n < Fintype.card ι then e ⟨n, h⟩ else x₀
  have reindex (f : ι → ℝ) : ∑ j ∈ range (M + 1), f (i j) = ∑ x, f x := by
    have hc : M + 1 = Fintype.card ι := Nat.sub_add_cancel (Nat.zero_lt_of_lt (e.symm x₀).isLt)
    rw [hc, ← Fin.sum_univ_eq_sum_range, ← e.sum_comp f]
    exact sum_congr rfl fun j _ => by simp [i, j.isLt]
  have hp' : Law M (p ∘ i) := ⟨fun j _ => hp (i j), (reindex p).trans hp1⟩
  have hq' : Law M (q ∘ i) := ⟨fun j _ => hq (i j), (reindex q).trans hq1⟩
  have h0' : ∀ j ≤ M, 0 ≤ (Y ∘ i) j := fun j _ => h0 (i j)
  have h1' : ∀ j ≤ M, (Y ∘ i) j ≤ 1 := fun j _ => h1 (i j)
  have hv (w : ι → ℝ) : Vr M (w ∘ i) (Y ∘ i) =
      (∑ x, w x * Y x ^ 2) - (∑ x, w x * Y x) ^ 2 :=
    congrArg₂ (· - ·) (reindex fun x => w x * Y x ^ 2)
      (congrArg (fun z : ℝ => z ^ 2) (reindex fun x => w x * Y x))
  have ht : TV M (p ∘ i) (q ∘ i) = (∑ x, |p x - q x|) / 2 :=
    congrArg (fun z : ℝ => z / 2) (reindex fun x => |p x - q x|)
  have hr : commonMean M (p ∘ i) (q ∘ i) (Y ∘ i) =
      (∑ x, min (p x) (q x) * Y x) / ∑ x, min (p x) (q x) :=
    congrArg₂ (· / ·) (reindex fun x => min (p x) (q x) * Y x)
      (reindex fun x => min (p x) (q x))
  have bound := variance_bound hp' hq' h0' h1'
  have refined := variance_refined hp' hq' h0' h1'
  rw [hv, hv, ht] at bound
  rw [hv, hv, ht, hr] at refined
  exact ⟨bound, refined⟩

end CF.P33.R9

namespace CF.P33.R9

open Finset IntermediateField

/-- All conclusions of Corollary 7.3, including the denominator observation,
hold for one and the same law. -/
theorem small_values_together {M : ℕ} (hM : 3 ≤ M) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∃ p, InClass M p ∧ 0 < D M p ∧ D M p < δ ∧ K < denom M p ∧
      Module.finrank ℚ ℚ⟮D M p⟯ = 2 * M - 1 ∧
      LinearIndependent ℚ (numbers M p) ∧
      (∀ i : Fin (M + 2), numbers M p i ∈ ℚ⟮D M p⟯) ∧
      (∀ d : ℕ → ℚ, (∃ j ≤ M, d j ≠ 0) → (∑ j ∈ range (M + 1), d j) = 0 →
        ℚ⟮dD M p fun j => (d j : ℝ)⟯ = ℚ⟮D M p⟯) := by
  obtain ⟨p, hp, hpos, hsmall, hden⟩ := small_values hM hδ K
  exact ⟨p, hp, hpos, hsmall, hden, (hp.good hM).degree,
    hp.linearIndependent hM, hp.numbers_mem hM,
    fun _ hd hs => hp.derivative_generates hM hd hs⟩

end CF.P33.R9

namespace CF.P33.R9

open Finset

/-- An odd total weight prevents the generating polynomial from vanishing at minus one. -/
theorem alternating_sum_ne_zero {M : ℕ} {p : ℕ → ℝ} (hM : 3 ≤ M) (hp : InClass M p) :
    (∑ j ∈ range (M + 1), p j * (-1 : ℝ) ^ j) ≠ 0 := by
  obtain ⟨z, rfl⟩ := hp
  let w := fun j => b M j + Lstep M * z j
  have hw : Cong M w := cong_class hM z
  have hS : (Sw w M : ℝ) ≠ 0 := by exact_mod_cast hw.Sw_pos.ne'
  intro h
  have hs : (∑ j ∈ range (M + 1), (w j : ℝ) * (-1 : ℝ) ^ j) = 0 := by
    calc
      _ = ∑ j ∈ range (M + 1), (Sw w M : ℝ) * (pw w M j * (-1 : ℝ) ^ j) := by
        refine sum_congr rfl fun j _ => ?_
        change _ = (Sw w M : ℝ) * ((w j : ℝ) / (Sw w M : ℝ) * (-1 : ℝ) ^ j)
        rw [← mul_assoc, mul_div_cancel₀ _ hS]
      _ = 0 := by
        rw [← mul_sum]
        exact mul_eq_zero.mpr (Or.inr h)
  let u := fun j : ℕ => if Odd j then w j else 0
  have hsign (j : ℕ) : (w j : ℝ) * (-1 : ℝ) ^ j = (w j : ℝ) - 2 * (u j : ℝ) := by
    rcases Nat.even_or_odd j with hj | hj
    · simp [u, Nat.not_odd_iff_even.mpr hj, hj.neg_one_pow]
    · simp only [u, hj, ↓reduceIte, hj.neg_one_pow]
      ring
  simp_rw [hsign] at hs
  rw [sum_sub_distrib, ← mul_sum, sub_eq_zero] at hs
  have he : Sw w M = 2 * ∑ j ∈ range (M + 1), u j := by
    unfold Sw
    exact_mod_cast hs
  have ho := hw.sum_odd hM
  omega

end CF.P33.R9
