import CF.P01.RealParityNearestCost
import Mathlib.Data.Finset.Lattice.Fold

/-! P01, thm:real-prescribed: published closed endpoints and sharp defect.
No parity-polytope theorem is assumed. All endpoints and interior values
are attained by finite sign laws; arbitrary real laws obey the same bounds. -/
open MeasureTheory
namespace CF.P01.RealParityRecursiveLaw
open CF.P01.RealParityTransport CF.P01.RealPrescribedWalshRounding
noncomputable section

def sourceTau {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i => |1-2*q i|)

theorem radius_eq_sourceTau (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : radius n q = sourceTau hn q := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun i _ => radius_le_coordinate n q i)
  · obtain ⟨i,hi⟩ := radius_attained n hn q hq
    rw [hi]
    exact Finset.inf'_le _ (Finset.mem_univ i)

def sourceCost {n : ℕ} (q : Fin n → ℝ) (e : Bool) : ℝ :=
  baseCost q + if parity (nearest q) = e then 0 else radius n q

theorem sourceCost_published (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (e : Bool) :
    sourceCost q e = (∑ i, min (q i) (1-q i)) +
      if parity (nearest q) = e then 0 else sourceTau hn q := by
  unfold sourceCost baseCost
  rw [radius_eq_sourceTau n hn q hq]

theorem costs_eq_sourceCost (n : ℕ) (q : Fin n → ℝ) :
    (costs n q).1 = sourceCost q false ∧ (costs n q).2 = sourceCost q true := by
  rw [costs_closed]
  cases h : parity (nearest q) <;> simp [costPair,sourceCost,h]

def sourceLower {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  -1+2*max 0 (1-sourceCost (negativeMeans m) false)
def sourceUpper {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  1-2*max 0 (1-sourceCost (negativeMeans m) true)
def sourceDefect {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  max |sourceUpper m-∏ i, m i| |sourceLower m-∏ i, m i|

theorem recursive_endpoints_eq_source {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, |m i| ≤ 1) :
    1-2*(interval n (negativeMeans m)).2 = sourceLower m ∧
      1-2*(interval n (negativeMeans m)).1 = sourceUpper m := by
  rw [interval_eq_costs n _ (negativeMeans_bounds m hm)]
  have hc := costs_eq_sourceCost n (negativeMeans m)
  change 1-2*min 1 (costs n (negativeMeans m)).1 = sourceLower m ∧
    1-2*max 0 (1-(costs n (negativeMeans m)).2) = sourceUpper m
  rw [hc.1,hc.2]
  constructor
  · unfold sourceLower
    simp only [min_def,max_def]
    split_ifs <;> linarith
  · rfl

theorem source_range_bound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1)
    (m : Fin n → ℝ) (hmB : ∀ i, |m i| ≤ 1) (hm : ∀ i, ∫ ω, X i ω ∂P = m i) :
    sourceLower m ≤ (∫ ω, ∏ i, X i ω ∂P) ∧
      (∫ ω, ∏ i, X i ω ∂P) ≤ sourceUpper m := by
  have h := real_product_range P X hX hB m hm
  rw [(recursive_endpoints_eq_source m hmB).1,(recursive_endpoints_eq_source m hmB).2] at h
  exact h

theorem source_range_attainment {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1)
    (z : ℝ) (hz : sourceLower m ≤ z ∧ z ≤ sourceUpper m) :
    ∃ p : PMF (Bits n),
      (∀ i, (∫ s, bitSign (s i) ∂p.toMeasure) = m i) ∧
      (∫ s, ∏ i, bitSign (s i) ∂p.toMeasure) = z := by
  apply exists_signPMF_for_moment m hm z
  rwa [(recursive_endpoints_eq_source m hm).1,(recursive_endpoints_eq_source m hm).2]

theorem source_endpoints_order {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    sourceLower m ≤ sourceUpper m := by
  have h := (interval_bounds n (negativeMeans m) (negativeMeans_bounds m hm)).2.1
  rw [← (recursive_endpoints_eq_source m hm).1,← (recursive_endpoints_eq_source m hm).2]
  linarith

theorem abs_sub_le_endpoint_max (L U z M : ℝ) (hz : L ≤ z ∧ z ≤ U) :
    |z-M| ≤ max |U-M| |L-M| := by
  have hu := le_trans (le_abs_self (U-M)) (le_max_left |U-M| |L-M|)
  have hl := le_trans (neg_le_abs (L-M)) (le_max_right |U-M| |L-M|)
  exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem source_defect_bound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1)
    (m : Fin n → ℝ) (hmB : ∀ i, |m i| ≤ 1) (hm : ∀ i, ∫ ω, X i ω ∂P = m i) :
    |(∫ ω, ∏ i, X i ω ∂P) - ∏ i, m i| ≤ sourceDefect m :=
  abs_sub_le_endpoint_max _ _ _ _ (source_range_bound P X hX hB m hmB hm)

theorem source_defect_attained {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    ∃ p : PMF (Bits n),
      (∀ i, (∫ s, bitSign (s i) ∂p.toMeasure) = m i) ∧
      |(∫ s, ∏ i, bitSign (s i) ∂p.toMeasure) - ∏ i, m i| = sourceDefect m := by
  have hord := source_endpoints_order m hm
  by_cases h : |sourceUpper m-∏ i, m i| ≤ |sourceLower m-∏ i, m i|
  · obtain ⟨p,hp,hj⟩ := source_range_attainment m hm (sourceLower m) ⟨le_rfl,hord⟩
    refine ⟨p,hp,?_⟩
    rw [hj,sourceDefect,max_eq_right h]
  · obtain ⟨p,hp,hj⟩ := source_range_attainment m hm (sourceUpper m) ⟨hord,le_rfl⟩
    refine ⟨p,hp,?_⟩
    rw [hj,sourceDefect,max_eq_left (le_of_not_ge h)]

end
end CF.P01.RealParityRecursiveLaw
#print axioms CF.P01.RealParityRecursiveLaw.source_range_bound
#print axioms CF.P01.RealParityRecursiveLaw.source_range_attainment
#print axioms CF.P01.RealParityRecursiveLaw.source_defect_bound
#print axioms CF.P01.RealParityRecursiveLaw.source_defect_attained
