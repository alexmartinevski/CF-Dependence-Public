import CF.P01.RealIntervalDefs

/-!
# P01 A16: the finite real cube and its sign/parity specialization

The product inequality holds on the full cube [-1,1]^s and for every finite
index set. Its proof is analytic induction. The exact sign identities retain
the parity/counting route used in the scientific source.
-/

namespace CF.P01.RealInterval

theorem abs_prod_le_one {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) :
    |∏ i ∈ s, x i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg (x i)) hx

theorem prod_mem_unitInterval {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) :
    -1 ≤ (∏ i ∈ s, x i) ∧ (∏ i ∈ s, x i) ≤ 1 :=
  abs_le.mp (abs_prod_le_one s x hx)

/-- A finite product on the full real unit cube loses at most the sum
of the coordinate losses. This includes negative coordinates and endpoints. -/
theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) :
    1 - (∏ i ∈ s, x i) ≤ ∑ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert a s ha ih =>
      have hxs : ∀ i ∈ s, |x i| ≤ 1 :=
        fun i hi => hx i (Finset.mem_insert_of_mem hi)
      have hxa : x a ≤ 1 :=
        (le_abs_self (x a)).trans (hx a (Finset.mem_insert_self a s))
      have hprod : (∏ i ∈ s, x i) ≤ 1 :=
        (prod_mem_unitInterval s x hxs).2
      have hsum := ih x hxs
      have hgap := mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hprod)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      nlinarith

/-- The form of the cube inequality that can be integrated directly. -/
theorem sum_le_card_sub_one_add_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) :
    (∑ i ∈ s, x i) ≤ (s.card : ℝ) - 1 + ∏ i ∈ s, x i := by
  have h := one_sub_prod_le_sum s x hx
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith

theorem sum_le_dimension_sub_one_add_prod {d : ℕ} (x : Fin d → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    (∑ i : Fin d, x i) ≤ (d : ℝ) - 1 + ∏ i : Fin d, x i := by
  simpa using sum_le_card_sub_one_add_prod Finset.univ x (fun i _ => hx i)

/-- The number of negative signs. For sign-valued coordinates, equality
to -1 is exactly negativity. -/
noncomputable def negativeCount {ι : Type*} (s : Finset ι) (ε : ι → ℝ) : ℕ := by
  classical
  exact (s.filter (fun i => ε i = -1)).card

theorem negativeCount_le_card {ι : Type*} (s : Finset ι) (ε : ι → ℝ) :
    negativeCount s ε ≤ s.card := by
  classical
  exact Finset.card_filter_le _ _

theorem sign_product_eq_neg_one_pow {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    (∏ i ∈ s, ε i) = (-1 : ℝ) ^ negativeCount s ε := by
  classical
  calc
    (∏ i ∈ s, ε i) = ∏ i ∈ s, (if ε i = -1 then (-1 : ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      rcases hε i hi with h | h <;> simp [h]
    _ = (-1 : ℝ) ^ negativeCount s ε := by
      rw [Finset.prod_ite]
      simp [negativeCount]

theorem sum_one_sub_sign_eq_two_negativeCount {ι : Type*}
    (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    (∑ i ∈ s, (1 - ε i)) = 2 * (negativeCount s ε : ℝ) := by
  classical
  calc
    (∑ i ∈ s, (1 - ε i)) = ∑ i ∈ s, (if ε i = -1 then (2 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases hε i hi with h | h <;> norm_num [h]
    _ = 2 * (negativeCount s ε : ℝ) := by
      rw [Finset.sum_ite]
      simp [negativeCount, mul_comm]

theorem negativeCount_eq_half_sum_one_sub {ι : Type*}
    (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    (negativeCount s ε : ℝ) = (∑ i ∈ s, (1 - ε i)) / 2 := by
  rw [sum_one_sub_sign_eq_two_negativeCount s ε hε]
  ring

theorem sum_sign_eq_card_sub_two_negativeCount {ι : Type*}
    (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    (∑ i ∈ s, ε i) = (s.card : ℝ) - 2 * (negativeCount s ε : ℝ) := by
  have h := sum_one_sub_sign_eq_two_negativeCount s ε hε
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith

theorem sign_product_eq_two_even_sub_one {ι : Type*}
    (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    (∏ i ∈ s, ε i) =
      2 * (if Even (negativeCount s ε) then (1 : ℝ) else 0) - 1 := by
  rw [sign_product_eq_neg_one_pow s ε hε, neg_one_pow_eq_ite]
  split_ifs <;> norm_num

theorem one_sub_sign_product_eq_two_odd {ι : Type*}
    (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    1 - (∏ i ∈ s, ε i) =
      2 * (if Odd (negativeCount s ε) then (1 : ℝ) else 0) := by
  rw [sign_product_eq_neg_one_pow s ε hε, neg_one_pow_eq_ite]
  by_cases he : Even (negativeCount s ε)
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · norm_num [he, Nat.not_even_iff_odd.mp he]

/-- The source parity bound is the sign specialization of the full cube
inequality, retained with the same coefficient 2 on both sides. -/
theorem two_odd_indicator_le_two_negativeCount {ι : Type*}
    (s : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    2 * (if Odd (negativeCount s ε) then (1 : ℝ) else 0) ≤
      2 * (negativeCount s ε : ℝ) := by
  have h := one_sub_prod_le_sum s ε (by
    intro i hi
    rcases hε i hi with h | h <;> simp [h])
  rw [one_sub_sign_product_eq_two_odd s ε hε,
    sum_one_sub_sign_eq_two_negativeCount s ε hε] at h
  exact h

end CF.P01.RealInterval

#print axioms CF.P01.RealInterval.one_sub_prod_le_sum
#print axioms CF.P01.RealInterval.two_odd_indicator_le_two_negativeCount
