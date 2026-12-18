import CF.P01.SaturationUpper
import CF.P01.BernoulliWitness

/-!
# P01 R53 — common-sign attainment in every unsaturated dimension

For theta_i >= 0, cos(theta_i) >= 0, and sum theta_i <= pi,
the product of the individual cosine means is at least the
cosine of the total angle. Hence the common fair-sign probability
coupling from R37 has exactly the positive sharp profile deficit.

The proof is finite induction plus the cosine addition identity.
There is no numerical search or finite enumeration of couplings.
-/

namespace CF.P01

open MeasureTheory

/-- The product of nonnegative individual cosines dominates the
    cosine of the sum of nonnegative angles in the unsaturated range. -/
theorem finite_cos_product_ge_cos_sum
    {ι : Type*} (s : Finset ι) (θ : ι → ℝ)
    (hθ : ∀ i ∈ s, 0 ≤ θ i)
    (hc : ∀ i ∈ s, 0 ≤ Real.cos (θ i))
    (hS : (∑ i ∈ s, θ i) ≤ Real.pi) :
    Real.cos (∑ i ∈ s, θ i) ≤
      ∏ i ∈ s, Real.cos (θ i) := by
  classical
  have hAll : ∀ u : Finset ι,
      (∀ i ∈ u, 0 ≤ θ i) →
      (∀ i ∈ u, 0 ≤ Real.cos (θ i)) →
      ((∑ i ∈ u, θ i) ≤ Real.pi) →
      Real.cos (∑ i ∈ u, θ i) ≤
        ∏ i ∈ u, Real.cos (θ i) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _ _ _
        simp
    | @insert a u hnot ih =>
        intro hθu hcu htot
        have ha0 : 0 ≤ θ a :=
          hθu a (Finset.mem_insert_self a u)
        have hca : 0 ≤ Real.cos (θ a) :=
          hcu a (Finset.mem_insert_self a u)
        have hsubθ : ∀ i ∈ u, 0 ≤ θ i :=
          fun i hi => hθu i (Finset.mem_insert_of_mem hi)
        have hsubc : ∀ i ∈ u, 0 ≤ Real.cos (θ i) :=
          fun i hi => hcu i (Finset.mem_insert_of_mem hi)
        have hsum0 : 0 ≤ ∑ i ∈ u, θ i :=
          Finset.sum_nonneg (fun i hi => hsubθ i hi)
        rw [Finset.sum_insert hnot] at htot
        have hsubπ : (∑ i ∈ u, θ i) ≤ Real.pi := by
          linarith
        have haπ : θ a ≤ Real.pi := by linarith
        have hsinA : 0 ≤ Real.sin (θ a) :=
          Real.sin_nonneg_of_nonneg_of_le_pi ha0 haπ
        have hsinU : 0 ≤ Real.sin (∑ i ∈ u, θ i) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hsum0 hsubπ
        have hPrev := ih hsubθ hsubc hsubπ
        have hProdBound :
            Real.cos (θ a) * Real.cos (∑ i ∈ u, θ i) ≤
              Real.cos (θ a) *
                (∏ i ∈ u, Real.cos (θ i)) :=
          mul_le_mul_of_nonneg_left hPrev hca
        rw [Finset.prod_insert hnot, Finset.sum_insert hnot]
        rw [Real.cos_add]
        nlinarith [mul_nonneg hsinA hsinU, hProdBound]
  exact hAll s hθ hc hS

/-- The actual common fair-sign coupling attains the exact
    non-saturated finite-dimensional cosine profile. -/
theorem common_sign_profile_attained
    {d : ℕ} (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i)
    (hc : ∀ i, 0 ≤ Real.cos (θ i))
    (hS : (∑ i : Fin d, θ i) ≤ Real.pi) :
    ‖factorizationDefect fairCoin
      (fun j b => angularCommonSign θ b j)‖ =
      (∏ j : Fin d, Real.cos (θ j)) -
        Real.cos (∑ j : Fin d, θ j) := by
  have hge : Real.cos (∑ j : Fin d, θ j) ≤
      ∏ j : Fin d, Real.cos (θ j) :=
    finite_cos_product_ge_cos_sum Finset.univ θ
      (fun i _ => hθ i) (fun i _ => hc i) hS
  have hCast :
      (∏ j : Fin d, (Real.cos (θ j) : ℂ)) =
        ((∏ j : Fin d, Real.cos (θ j) : ℝ) : ℂ) := by
    norm_cast
  rw [fairCoin_angular_defect, hCast]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonpos (by linarith only [hge])]
  ring

end CF.P01

#print axioms CF.P01.finite_cos_product_ge_cos_sum
#print axioms CF.P01.common_sign_profile_attained
