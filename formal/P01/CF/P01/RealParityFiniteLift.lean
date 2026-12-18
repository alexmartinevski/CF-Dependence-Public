import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Positivity

/-! Finite conditional lift, including zero partition masses.
The full old law and every old observable are preserved. -/
namespace CF.P01.RealParityFiniteLift
noncomputable section
variable {S : Type*} [Fintype S]

def rowMass (μ : S → ℝ) (p : S → Bool) (a : Bool) : ℝ :=
  ∑ s, if p s = a then μ s else 0

def kernel (R : Bool → ℝ) (w : Bool → Bool → ℝ) (a b : Bool) : ℝ :=
  if R a = 0 then (if b then 0 else 1) else w a b / R a

theorem rowMass_nonneg (μ : S → ℝ) (p : S → Bool)
    (hμ : ∀ s, 0 ≤ μ s) (a : Bool) : 0 ≤ rowMass μ p a := by
  apply Finset.sum_nonneg
  intro s _
  split_ifs
  · exact hμ s
  · exact le_rfl

theorem kernel_sum (R : Bool → ℝ) (w : Bool → Bool → ℝ)
    (hrow : ∀ a, ∑ b, w a b = R a) (a : Bool) :
    (∑ b, kernel R w a b) = 1 := by
  by_cases h : R a = 0
  · simp [kernel, h]
  · simp only [kernel, if_neg h]
    rw [← Finset.sum_div, hrow a, div_self h]

theorem kernel_nonneg (R : Bool → ℝ) (w : Bool → Bool → ℝ)
    (hR : ∀ a, 0 ≤ R a) (hw : ∀ a b, 0 ≤ w a b) (a b : Bool) :
    0 ≤ kernel R w a b := by
  unfold kernel
  split_ifs <;> first | positivity | exact div_nonneg (hw a b) (hR a)

theorem row_mul_kernel (R : Bool → ℝ) (w : Bool → Bool → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = R a)
    (a b : Bool) : R a * kernel R w a b = w a b := by
  by_cases h : R a = 0
  · have hz : w a b = 0 := by
      have hb := Finset.single_le_sum (fun b _ => hw a b) (Finset.mem_univ b)
      rw [hrow a, h] at hb
      exact le_antisymm hb (hw a b)
    simp [kernel, h, hz]
  · simp only [kernel, if_neg h]
    exact mul_div_cancel₀ (w a b) h

def liftedMass (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (z : S × Bool) : ℝ := μ z.1 * kernel (rowMass μ p) w (p z.1) z.2

theorem liftedMass_nonneg (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hw : ∀ a b, 0 ≤ w a b) (z : S × Bool) :
    0 ≤ liftedMass μ p w z :=
  mul_nonneg (hμ z.1) (kernel_nonneg _ w (rowMass_nonneg μ p hμ) hw _ _)

theorem liftedMass_marginal (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hrow : ∀ a, ∑ b, w a b = rowMass μ p a) (s : S) :
    (∑ b, liftedMass μ p w (s,b)) = μ s := by
  simp only [liftedMass, ← Finset.mul_sum, kernel_sum _ _ hrow, mul_one]

theorem liftedMass_sum (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hμsum : ∑ s, μ s = 1) (hrow : ∀ a, ∑ b, w a b = rowMass μ p a) :
    (∑ z, liftedMass μ p w z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [liftedMass_marginal μ p w hrow]
  exact hμsum

theorem liftedMass_table (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = rowMass μ p a)
    (a b : Bool) :
    (∑ s, if p s = a then liftedMass μ p w (s,b) else 0) = w a b := by
  calc
    _ = ∑ s, (if p s = a then μ s else 0) * kernel (rowMass μ p) w a b := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : p s = a <;> simp [liftedMass, hs]
    _ = rowMass μ p a * kernel (rowMass μ p) w a b := by
      rw [← Finset.sum_mul]; rfl
    _ = w a b := row_mul_kernel _ _ hw hrow a b

theorem liftedMass_observable (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hrow : ∀ a, ∑ b, w a b = rowMass μ p a) (f : S → ℝ) :
    (∑ z : S × Bool, liftedMass μ p w z * f z.1) = ∑ s, μ s * f s := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ b : Bool, liftedMass μ p w (s,b) * f s) = μ s * f s
  rw [← Finset.sum_mul, liftedMass_marginal μ p w hrow]

def liftedPMF (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hμsum : ∑ s, μ s = 1)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = rowMass μ p a) :
    PMF (S × Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (liftedMass μ p w z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => liftedMass_nonneg μ p w hμ hw z),
      liftedMass_sum μ p w hμsum hrow]
    simp)

theorem liftedPMF_toReal (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hμsum : ∑ s, μ s = 1)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = rowMass μ p a)
    (z : S × Bool) :
    (liftedPMF μ p w hμ hμsum hw hrow z).toReal = liftedMass μ p w z := by
  exact ENNReal.toReal_ofReal (liftedMass_nonneg μ p w hμ hw z)

theorem liftedPMF_observable [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (hμsum : ∑ s, μ s = 1)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = rowMass μ p a)
    (f : S → ℝ) :
    (∫ z, f z.1 ∂(liftedPMF μ p w hμ hμsum hw hrow).toMeasure) =
      ∑ s, μ s * f s := by
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, liftedPMF_toReal]
  exact liftedMass_observable μ p w hrow f

end
end CF.P01.RealParityFiniteLift
#print axioms CF.P01.RealParityFiniteLift.liftedMass_table
#print axioms CF.P01.RealParityFiniteLift.liftedMass_observable
#print axioms CF.P01.RealParityFiniteLift.liftedPMF_toReal
