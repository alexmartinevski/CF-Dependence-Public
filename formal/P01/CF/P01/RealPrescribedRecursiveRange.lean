import CF.P01.RealParityCostRecurrence
import CF.P01.RealPrescribedWalshMeasure

/-! Exact prescribed-real-mean product range, in recursive endpoint form.
Upper bounds hold on arbitrary probability spaces. Every point in the
interval is attained by a genuine finite sign PMF. -/
open MeasureTheory
namespace CF.P01.RealParityRecursiveLaw
open CF.P01.RealPrescribedWalshRounding
noncomputable section

theorem bitSign_xor (a b : Bool) : bitSign (Bool.xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> simp [bitSign]

theorem product_bitSign {n : ℕ} (s : Bits n) :
    (∏ i, bitSign (s i)) = bitSign (parity s) := by
  induction n with
  | zero => simp [parity,bitSign]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih]
    change bitSign (s 0) * bitSign (parity (fun i => s i.succ)) =
      bitSign (Bool.xor (parity (fun i => s i.succ)) (s 0))
    rw [bitSign_xor, mul_comm]

theorem weighted_bitSign {S : Type*} [Fintype S] (μ : S → ℝ)
    (hs : ∑ s, μ s = 1) (f : S → Bool) :
    (∑ s, μ s * bitSign (f s)) = 1-2*eventMass μ f := by
  have point (b : Bool) (v : ℝ) :
      v * bitSign b = v-2*(if b = true then v else 0) := by
    cases b <;> simp [bitSign] <;> ring
  simp_rw [point]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  rfl

theorem lawPMF_marginal {n : ℕ} (q : Fin n → ℝ) (t : ℝ) (μ : Bits n → ℝ)
    (h : Law q t μ) (i : Fin n) :
    (∫ s, bitSign (s i) ∂(lawPMF q t μ h).toMeasure) = 1-2*q i := by
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, lawPMF_toReal]
  rw [weighted_bitSign μ h.total]
  exact congrArg (fun x : ℝ => 1-2*x) (h.marginal i)

theorem lawPMF_joint {n : ℕ} (q : Fin n → ℝ) (t : ℝ) (μ : Bits n → ℝ)
    (h : Law q t μ) :
    (∫ s, ∏ i, bitSign (s i) ∂(lawPMF q t μ h).toMeasure) = 1-2*t := by
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, lawPMF_toReal, product_bitSign]
  rw [weighted_bitSign μ h.total]
  exact congrArg (fun x : ℝ => 1-2*x) h.odd

def negativeMeans {n : ℕ} (m : Fin n → ℝ) (i : Fin n) : ℝ := (1-m i)/2

theorem negativeMeans_bounds {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    ∀ i, 0 ≤ negativeMeans m i ∧ negativeMeans m i ≤ 1 := by
  intro i
  have h := abs_le.mp (hm i)
  unfold negativeMeans
  constructor <;> linarith

theorem exists_signPMF_for_moment {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1)
    (z : ℝ)
    (hz : 1-2*(interval n (negativeMeans m)).2 ≤ z ∧
      z ≤ 1-2*(interval n (negativeMeans m)).1) :
    ∃ p : PMF (Bits n),
      (∀ i, (∫ s, bitSign (s i) ∂p.toMeasure) = m i) ∧
      (∫ s, ∏ i, bitSign (s i) ∂p.toMeasure) = z := by
  have ht : (interval n (negativeMeans m)).1 ≤ (1-z)/2 ∧
      (1-z)/2 ≤ (interval n (negativeMeans m)).2 := ⟨by linarith [hz.2],by linarith [hz.1]⟩
  obtain ⟨μ,hμ⟩ := exists_law n (negativeMeans m) (negativeMeans_bounds m hm) ((1-z)/2) ht
  refine ⟨lawPMF (negativeMeans m) ((1-z)/2) μ hμ, ?_, ?_⟩
  · intro i
    rw [lawPMF_marginal]
    unfold negativeMeans
    ring
  · rw [lawPMF_joint]
    ring

theorem real_product_range {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1)
    (m : Fin n → ℝ) (hm : ∀ i, ∫ ω, X i ω ∂P = m i) :
    1-2*(interval n (negativeMeans m)).2 ≤ (∫ ω, ∏ i, X i ω ∂P) ∧
      (∫ ω, ∏ i, X i ω ∂P) ≤ 1-2*(interval n (negativeMeans m)).1 := by
  have hmB : ∀ i, |m i| ≤ 1 := by
    intro i
    have hn := norm_integral_le_of_norm_le_const (μ := P) (f := X i) (C := (1 : ℝ))
      (by simpa only [Real.norm_eq_abs] using hB i)
    simpa [hm i] using hn
  let μ := roundedMass P X
  have hsum : ∑ s, μ s = 1 := roundedMass_sum P X hX hB
  let t := eventMass μ parity
  have hμ : Law (negativeMeans m) t μ := by
    constructor
    · exact roundedMass_nonneg P X hB
    · exact hsum
    · intro i
      have hi : (∑ s, μ s * bitSign (s i)) = m i := by
        have h := roundedMass_subset_moment P X hX hB {i}
        simpa [μ,hm i] using h
      rw [weighted_bitSign μ hsum] at hi
      change eventMass μ (fun s => s i) = (1-m i)/2
      linarith
    · rfl
  have ht := law_in_interval n (negativeMeans m) (negativeMeans_bounds m hmB) t μ hμ
  have hj : (∫ ω, ∏ i, X i ω ∂P) = 1-2*t := by
    have h := roundedMass_subset_moment P X hX hB Finset.univ
    simp only [product_bitSign] at h
    change (∑ s, μ s * bitSign (parity s)) = _ at h
    rw [weighted_bitSign μ hsum] at h
    exact h.symm
  rw [hj]
  constructor <;> linarith [ht.1,ht.2]

end
end CF.P01.RealParityRecursiveLaw
#print axioms CF.P01.RealParityRecursiveLaw.exists_signPMF_for_moment
#print axioms CF.P01.RealParityRecursiveLaw.real_product_range
