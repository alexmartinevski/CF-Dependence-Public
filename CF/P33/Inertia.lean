module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.GroupWithZero.WithZero
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.Valuation.ValuationSubring


@[expose] public section

/-! # P33 · Inertia on one side of a Newton polygon

`Inert I v π` lists the three facts about an inertia group `I` that the argument uses: `I` preserves
the valuation, acts trivially on residues, and an element fixed by `I` has the valuation of an
integral power of `π`. The lemma of the paper follows without wild inertia: on a side of slope
`h/s` in lowest terms the roots form one orbit, and for `s` prime to the residue characteristic
the ratios `y/x` have distinct residues, so `I` acts through a finite group of residues. -/

namespace CF.P33

open Polynomial WithZero

variable {K I : Type*} [Field K] [Group I] [MulSemiringAction I K]

/-- What is used about the inertia group `I` at a place `v` with rational uniformizer `π`. -/
structure Inert (I : Type*) [Group I] [MulSemiringAction I K] (v : Valuation K ℤᵐ⁰) (π : K) :
    Prop where
  inv : ∀ (σ : I) (x : K), v (σ • x) = v x
  res : ∀ (σ : I) (x : K), v x ≤ 1 → v (σ • x - x) < 1
  fix : ∀ x : K, x ≠ 0 → (∀ σ : I, σ • x = x) → ∃ n : ℤ, v x = v π ^ n
  pos : π ≠ 0
  lt : v π < 1

variable {v : Valuation K ℤᵐ⁰} {π : K}

namespace Inert

theorem v0 (H : Inert I v π) : v π ≠ 0 := (v.ne_zero_iff).2 H.pos

theorem zpow_inj (H : Inert I v π) {a b : ℤ} (h : v π ^ a = v π ^ b) : a = b :=
  zpow_right_injective₀ (zero_lt_iff.2 H.v0) H.lt.ne h

/-- The product of a finite stable set is fixed. -/
theorem prod_fixed (S : Finset K) (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S) (σ : I) :
    σ • ∏ x ∈ S, x = ∏ x ∈ S, x := by
  rw [Finset.smul_prod']
  refine Finset.prod_bij (fun x _ => σ • x) (fun x hx => hS σ x hx)
    (fun x _ y _ h => MulAction.injective σ h) (fun y hy => ⟨σ⁻¹ • y, hS _ y hy, by simp⟩)
    (fun _ _ => rfl)

/-- The orbit size is divisible by the denominator of the slope. -/
theorem dvd_card (H : Inert I v π) (O : Finset K) (hO : ∀ (σ : I), ∀ x ∈ O, σ • x ∈ O)
    {s : ℕ} {h : ℤ} (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h) (hv : ∀ x ∈ O, v x ^ s = v π ^ h) :
    s ∣ O.card := by
  have hne : ∀ x ∈ O, x ≠ 0 := fun x hx h0 => by
    have := hv x hx
    rw [h0, map_zero, zero_pow hs.ne'] at this
    exact zpow_ne_zero h H.v0 this.symm
  obtain ⟨n, hn⟩ := H.fix _ (Finset.prod_ne_zero_iff.2 hne) (prod_fixed O hO)
  have h1 : v π ^ (h * O.card) = v π ^ (n * s) := by
    rw [zpow_mul (v π) n, ← hn, map_prod, zpow_natCast, ← Finset.prod_pow, Finset.prod_congr rfl hv,
      Finset.prod_const, zpow_mul, zpow_natCast]
  have h2 := H.zpow_inj h1
  have h3 : (s : ℤ) ∣ h * O.card := ⟨n, by rw [h2]; ring⟩
  exact_mod_cast hsh.dvd_of_dvd_mul_left h3

/-- A stable set with at most `s` elements of slope `h/s` is one orbit with exactly `s` elements. -/
theorem single_orbit [Finite I] (H : Inert I v π) (S : Finset K)
    (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S)
    {s : ℕ} {h : ℤ} (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h) (hv : ∀ x ∈ S, v x ^ s = v π ^ h)
    (hc : S.card ≤ s) {x : K} (hx : x ∈ S) :
    S.card = s ∧ ∀ y ∈ S, ∃ σ : I, σ • x = y := by
  classical
  have hfin : (MulAction.orbit I x).Finite := Set.finite_range _
  set O := hfin.toFinset
  have hmem : ∀ y, y ∈ O ↔ ∃ σ : I, σ • x = y := fun y => by
    simp [O, MulAction.mem_orbit_iff]
  have hOS : O ⊆ S := fun y hy => by
    obtain ⟨σ, rfl⟩ := (hmem y).1 hy; exact hS σ x hx
  have hO : ∀ (σ : I), ∀ y ∈ O, σ • y ∈ O := fun σ y hy => by
    obtain ⟨τ, rfl⟩ := (hmem y).1 hy; exact (hmem _).2 ⟨σ * τ, mul_smul _ _ _⟩
  have hd := H.dvd_card O hO hs hsh (fun y hy => hv y (hOS hy))
  have hpos : 0 < O.card := Finset.card_pos.2 ⟨x, (hmem x).2 ⟨1, one_smul _ _⟩⟩
  have hle := Nat.le_of_dvd hpos hd
  have hle2 := Finset.card_le_card hOS
  have heq : O = S := Finset.eq_of_subset_of_card_le hOS (by omega)
  exact ⟨by omega, fun y hy => (hmem y).1 (heq ▸ hy)⟩

/-- Height one: if the product of a stable set of elements on one side of the unit circle has the
valuation `π^(±1)`, the set is one orbit. -/
theorem eisenstein_orbit [Finite I] (H : Inert I v π) (S : Finset K)
    (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S) (hv : ∀ x ∈ S, v x < 1) (h0 : ∀ x ∈ S, x ≠ 0)
    (hprod : ∏ x ∈ S, v x = v π) {x : K} (hx : x ∈ S) :
    (∀ y ∈ S, ∃ σ : I, σ • x = y) ∧ ∀ y ∈ S, v y ^ S.card = v π ^ (1 : ℤ) := by
  classical
  have hfin : (MulAction.orbit I x).Finite := Set.finite_range _
  set O := hfin.toFinset
  have hmem : ∀ y, y ∈ O ↔ ∃ σ : I, σ • x = y := fun y => by
    simp [O, MulAction.mem_orbit_iff]
  have hOS : O ⊆ S := fun y hy => by
    obtain ⟨σ, rfl⟩ := (hmem y).1 hy; exact hS σ x hx
  have hO : ∀ (σ : I), ∀ y ∈ O, σ • y ∈ O := fun σ y hy => by
    obtain ⟨τ, rfl⟩ := (hmem y).1 hy; exact (hmem _).2 ⟨σ * τ, mul_smul _ _ _⟩
  have hxO : x ∈ O := (hmem x).2 ⟨1, one_smul _ _⟩
  obtain ⟨n, hn⟩ := H.fix _ (Finset.prod_ne_zero_iff.2 fun y hy => h0 y (hOS hy)) (prod_fixed O hO)
  rw [map_prod] at hn
  have hlt : ∏ y ∈ O, v y < 1 := by
    rw [← Finset.mul_prod_erase _ _ hxO]
    exact mul_lt_one_of_lt_of_le (hv x hx)
      (Finset.prod_le_one' fun y hy => (hv y (hOS (Finset.mem_of_mem_erase hy))).le)
  have hn1 : 1 ≤ n := by
    by_contra hcon
    have : (1 : ℤᵐ⁰) ≤ v π ^ n := by
      have := zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 H.v0) H.lt.le (show n ≤ 0 by omega)
      simpa using this
    rw [hn] at hlt; exact absurd hlt (not_lt.2 this)
  have hle : ∏ y ∈ O, v y ≤ v π := by
    rw [hn]
    simpa using zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 H.v0) H.lt.le hn1
  have heq : O = S := by
    by_contra hne
    obtain ⟨z, hzS, hzO⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hOS hne)
    have hsd : ∏ y ∈ S \ O, v y < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_sdiff.2 ⟨hzS, hzO⟩)]
      exact mul_lt_one_of_lt_of_le (hv z hzS) (Finset.prod_le_one' fun y hy =>
        (hv y (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hy)).1).le)
    have h1 := Finset.prod_sdiff (f := fun y => v y) hOS
    rw [hprod] at h1
    have h2 : (∏ y ∈ S \ O, v y) * ∏ y ∈ O, v y < 1 * v π :=
      mul_lt_mul'' hsd (lt_of_le_of_ne hle ?_) zero_le zero_le 
    · rw [h1, one_mul] at h2; exact lt_irrefl _ h2
    · intro h3
      rw [h3] at h1
      have := mul_right_cancel₀ H.v0 (h1.trans (one_mul _).symm)
      exact hsd.ne this
  have htr : ∀ y ∈ S, ∃ σ : I, σ • x = y := fun y hy => (hmem y).1 (heq ▸ hy)
  refine ⟨htr, fun y hy => ?_⟩
  have hc : ∀ z ∈ S, v z = v y := fun z hz => by
    obtain ⟨σ, rfl⟩ := htr y hy
    obtain ⟨τ, rfl⟩ := htr z hz
    rw [H.inv, H.inv]
  rw [zpow_one, ← hprod, Finset.prod_congr rfl hc, Finset.prod_const]

end Inert

/-- Coefficients of a product of linear factors with roots of valuation at most `c`. -/
theorem v_coeff_prod_le (v : Valuation K ℤᵐ⁰) (S : Finset K) {c : ℤᵐ⁰} (hc : ∀ y ∈ S, v y ≤ c)
    (j : ℕ) : v ((∏ y ∈ S, (X - C y)).coeff j) * c ^ j ≤ c ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    rcases j with _ | j
    · simp
    · simp [coeff_one]
  | insert a S ha ih =>
    have ih' := ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    have hac := hc a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, coeff_sub, coeff_C_mul]
    have h2 : v (a * (∏ y ∈ S, (X - C y)).coeff j) * c ^ j ≤ c ^ (S.card + 1) := by
      rw [map_mul, mul_assoc, pow_succ']
      exact mul_le_mul' hac (ih' j)
    have h1 : v ((X * ∏ y ∈ S, (X - C y)).coeff j) * c ^ j ≤ c ^ (S.card + 1) := by
      rcases j with _ | j
      · simp
      · rw [coeff_X_mul, pow_succ c j, ← mul_assoc, pow_succ]
        exact mul_le_mul' (ih' j) le_rfl
    rcases le_total (v ((X * ∏ y ∈ S, (X - C y)).coeff j))
      (v (a * (∏ y ∈ S, (X - C y)).coeff j)) with h | h
    · exact (mul_le_mul' ((v.map_sub _ _).trans (max_le h le_rfl)) le_rfl).trans h2
    · exact (mul_le_mul' ((v.map_sub _ _).trans (max_le le_rfl h)) le_rfl).trans h1

namespace Inert

/-- On a tame side the roots are pairwise at the maximal distance. -/
theorem v_sub_eq (H : Inert I v π) (S : Finset K) (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S)
    {s : ℕ} {h : ℤ} (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h) (hv : ∀ x ∈ S, v x ^ s = v π ^ h)
    (hc : S.card = s) (htame : v (s : K) = 1) {x y : K} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    v (x - y) = v x := by
  classical
  have hvall : ∀ z ∈ S, v z = v x := fun z hz =>
    (pow_left_inj₀ zero_le zero_le hs.ne').1 ((hv z hz).trans (hv x hx).symm)
  have hx0 : v x ≠ 0 := fun h0 => by
    have := hv x hx; rw [h0, zero_pow hs.ne'] at this; exact zpow_ne_zero h H.v0 this.symm
  set q : K[X] := ∏ z ∈ S, (X - C z) with hq
  have hqm : q.Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have hqd : q.natDegree = s := by
    rw [hq, natDegree_prod_of_monic _ _ fun z _ => monic_X_sub_C z]; simp [hc]
  -- the coefficients of `q` are fixed by inertia
  have hqfix : ∀ (σ : I) j, σ • q.coeff j = q.coeff j := fun σ j => by
    have h1 : q.map (MulSemiringAction.toRingHom I K σ) = q := by
      rw [hq, Polynomial.map_prod]
      refine Finset.prod_bij (fun z _ => σ • z) (fun z hz => hS σ z hz)
        (fun a _ b _ h => MulAction.injective σ h)
        (fun z hz => ⟨σ⁻¹ • z, hS _ z hz, by simp⟩) (fun z _ => by simp)
    have := congrArg (fun p => p.coeff j) h1
    simpa [coeff_map] using this
  -- hence strict inequality for the intermediate coefficients
  have hstrict : ∀ j, 0 < j → j < s → v (q.coeff j) * v x ^ j < v x ^ s := fun j hj hjs => by
    have hle := v_coeff_prod_le v S (fun z hz => (hvall z hz).le) j
    rw [hc] at hle
    refine lt_of_le_of_ne hle fun heq => ?_
    have hqj : q.coeff j ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at heq
      exact pow_ne_zero s hx0 heq.symm
    obtain ⟨n, hn⟩ := H.fix _ hqj (fun σ => hqfix σ j)
    rw [hn] at heq
    have h1 : v π ^ (n * s + h * j) = v π ^ (h * s) := by
      have := congrArg (· ^ s) heq
      simp only [mul_pow] at this
      rw [← pow_mul, mul_comm j s, pow_mul, hv x hx, ← zpow_natCast, ← zpow_mul, ← zpow_natCast,
        ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ H.v0] at this
      exact this
    have h2 := H.zpow_inj h1
    have h3 : (s : ℤ) ∣ h * j := ⟨h - n, by linarith⟩
    have h4 : s ∣ j := by exact_mod_cast hsh.dvd_of_dvd_mul_left h3
    exact absurd (Nat.le_of_dvd hj h4) (by omega)
  -- the derivative at `x`
  have hder : (derivative q).eval x = ∏ z ∈ S.erase x, (x - z) := by
    have := Lagrange.eval_nodal_derivative_eval_node_eq (s := S) (v := id) hx
    simpa [Lagrange.nodal, hq, eval_prod] using this
  have hdv : v ((derivative q).eval x) = v x ^ (s - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hdd : (derivative q).natDegree < t + 1 := by
      have := natDegree_derivative_lt (p := q) (by omega); omega
    rw [eval_eq_sum_range' hdd, Finset.sum_range_succ, add_comm]
    have htop : v ((derivative q).coeff t * x ^ t) = v x ^ t := by
      rw [coeff_derivative, map_mul, map_mul, map_pow]
      have : q.coeff (t + 1) = 1 := by rw [← hqd]; exact hqm.coeff_natDegree
      rw [this]
      have h2 : v ((t : K) + 1) = 1 := by exact_mod_cast htame
      rw [h2]; simp
    rw [Valuation.map_add_eq_of_lt_left, htop]
    · simp
    · rw [htop]
      refine v.map_sum_lt (pow_ne_zero _ hx0) fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [coeff_derivative]
      have h1 := hstrict (j + 1) (by omega) (by omega)
      have h2 : v ((j : K) + 1) ≤ 1 := by
        have := (algebraMap ℕ v.integer (j + 1)).2
        rw [Valuation.mem_integer_iff] at this
        simpa using this
      rw [map_mul, map_mul, map_pow]
      have h3 : v (q.coeff (j + 1)) * v x ^ j < v x ^ t := by
        refine lt_of_mul_lt_mul_right (a := v x) ?_ zero_le
        rw [mul_assoc, ← pow_succ, ← pow_succ]; exact h1
      calc v (q.coeff (j + 1)) * v ((j : K) + 1) * v x ^ j
          = v ((j : K) + 1) * (v (q.coeff (j + 1)) * v x ^ j) := by
            rw [mul_comm (v (q.coeff (j + 1))), mul_assoc]
        _ ≤ 1 * (v (q.coeff (j + 1)) * v x ^ j) := mul_le_mul' h2 le_rfl
        _ < _ := by rw [one_mul]; exact h3
  -- each factor is at most `v x`, so none is smaller
  have hle : ∀ z ∈ S, v (x - z) ≤ v x := fun z hz =>
    (v.map_sub _ _).trans (max_le le_rfl (hvall z hz).le)
  refine le_antisymm (hle y hy) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hyE : y ∈ S.erase x := Finset.mem_erase.2 ⟨fun h => hxy h.symm, hy⟩
  rw [hder, map_prod, ← Finset.mul_prod_erase _ _ hyE] at hdv
  have hcard : ((S.erase x).erase y).card + 1 = s - 1 := by
    rw [Finset.card_erase_of_mem hyE, Finset.card_erase_of_mem hx, hc]
    have : 0 < (S.erase x).card := Finset.card_pos.2 ⟨y, hyE⟩
    rw [Finset.card_erase_of_mem hx, hc] at this
    omega
  have h1 : ∏ z ∈ (S.erase x).erase y, v (x - z) ≤ v x ^ ((S.erase x).erase y).card :=
    Finset.prod_le_pow_card _ _ _ fun z hz =>
      hle z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
  have h2 : v (x - y) * ∏ z ∈ (S.erase x).erase y, v (x - z) < v x ^ (s - 1) := by
    rw [← hcard, pow_succ']
    exact (mul_le_mul' le_rfl h1).trans_lt
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 (pow_ne_zero _ hx0)))
  exact h2.ne hdv

/-- On a tame side an element of inertia fixing one root fixes them all. -/
theorem fix_all (H : Inert I v π) (S : Finset K) (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S)
    {s : ℕ} {h : ℤ} (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h) (hv : ∀ x ∈ S, v x ^ s = v π ^ h)
    (hc : S.card = s) (htame : v (s : K) = 1) {x y : K} (hx : x ∈ S) (hy : y ∈ S) {ω : I}
    (hω : v (ω • x - x) < v x) : ω • y = y := by
  have hvy : v y = v x :=
    (pow_left_inj₀ zero_le zero_le hs.ne').1 ((hv y hy).trans (hv x hx).symm)
  have hx0 : v x ≠ 0 := fun h0 => by
    have := hv x hx; rw [h0, zero_pow hs.ne'] at this; exact zpow_ne_zero h H.v0 this.symm
  have hx0' : x ≠ 0 := (v.ne_zero_iff).1 hx0
  have hfx : ω • x = x := by
    by_contra hne
    have := H.v_sub_eq S hS hs hsh hv hc htame (hS ω x hx) hx hne
    rw [H.inv] at this
    exact hω.ne this
  by_contra hne
  have h1 := H.v_sub_eq S hS hs hsh hv hc htame (hS ω y hy) hy hne
  rw [H.inv, hvy] at h1
  have h2 : ω • y - y = (ω • (y / x) - y / x) * x := by
    rw [sub_mul, div_mul_cancel₀ _ hx0', smul_div₀', hfx, div_mul_cancel₀ _ hx0']
  have h3 : v (ω • (y / x) - y / x) < 1 := H.res ω _ (by rw [map_div₀, hvy, div_self hx0])
  rw [h2, map_mul] at h1
  have := mul_lt_mul_of_pos_right h3 (zero_lt_iff.2 hx0)
  rw [h1, one_mul] at this
  exact lt_irrefl _ this

/-- **Lemma 4.1, tame part.** Inertia acts on a tame side through the powers of one element. -/
theorem tame_cyclic [Finite I] (H : Inert I v π) (S : Finset K)
    (hS : ∀ (σ : I), ∀ x ∈ S, σ • x ∈ S)
    {s : ℕ} {h : ℤ} (hs : 0 < s) (hsh : IsCoprime (s : ℤ) h) (hv : ∀ x ∈ S, v x ^ s = v π ^ h)
    (hc : S.card = s) (htame : v (s : K) = 1) :
    ∃ σ : I, ∀ τ : I, ∃ k : ℤ, ∀ y ∈ S, τ • y = σ ^ k • y := by
  obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hx0 : v x ≠ 0 := fun h0 => by
    have := hv x hx; rw [h0, zero_pow hs.ne'] at this; exact zpow_ne_zero h H.v0 this.symm
  have hx0' : x ≠ 0 := (v.ne_zero_iff).1 hx0
  let R := v.valuationSubring
  have hu : ∀ σ : I, v (σ • x / x) = 1 := fun σ => by rw [map_div₀, H.inv, div_self hx0]
  let u : I → R := fun σ => ⟨σ • x / x, (hu σ).le⟩
  have hlt : ∀ r : R, IsLocalRing.residue R r = 0 ↔ v (r : K) < 1 := fun r => by
    rw [IsLocalRing.residue_eq_zero_iff, ← Valuation.mem_maximalIdeal_iff]
    
  let χ : I →* IsLocalRing.ResidueField R :=
    { toFun := fun σ => IsLocalRing.residue R (u σ)
      map_one' := by
        have : u 1 = 1 := Subtype.ext (by simp [u, hx0'])
        rw [this, map_one]
      map_mul' := fun σ τ => by
        rw [← map_mul, ← sub_eq_zero, ← map_sub, hlt]
        have : ((u (σ * τ) - u σ * u τ : R) : K) =
            (σ • (τ • x / x) - τ • x / x) * (σ • x / x) := by
          have hσx : σ • x ≠ 0 := (smul_ne_zero_iff_ne σ).2 hx0'
          simp only [u, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, mul_smul, smul_div₀']
          field_simp
        rw [this, map_mul, hu, mul_one]
        exact H.res σ _ (hu τ).le }
  let ψ : I →* (IsLocalRing.ResidueField R)ˣ := χ.toHomUnits
  have : Finite ψ.range := Set.finite_range ψ
  obtain ⟨⟨g, σ, hσ⟩, hg⟩ := IsCyclic.exists_generator (α := ψ.range)
  refine ⟨σ, fun τ => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨ψ τ, τ, rfl⟩)
  refine ⟨k, fun y hy => ?_⟩
  have hk' : ψ (σ ^ k) = ψ τ := by
    rw [map_zpow, hσ]; exact congrArg Subtype.val hk
  have h1 : χ ((σ ^ k)⁻¹ * τ) = 1 := by
    have : ψ ((σ ^ k)⁻¹ * τ) = 1 := by rw [map_mul, map_inv, hk', inv_mul_cancel]
    exact congrArg Units.val this
  have h2 : v (((σ ^ k)⁻¹ * τ) • x - x) < v x := by
    have h3 : IsLocalRing.residue R (u ((σ ^ k)⁻¹ * τ) - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero]; exact h1
    rw [hlt] at h3
    have h4 : ((σ ^ k)⁻¹ * τ) • x - x = ((u ((σ ^ k)⁻¹ * τ) - 1 : R) : K) * x := by
      simp only [u, AddSubgroupClass.coe_sub, OneMemClass.coe_one]
      field_simp
    rw [h4, map_mul]
    simpa using mul_lt_mul_of_pos_right h3 (zero_lt_iff.2 hx0)
  have h5 := H.fix_all S hS hs hsh hv hc htame hx hy h2
  rw [mul_smul, inv_smul_eq_iff] at h5
  exact h5

end Inert

end CF.P33
