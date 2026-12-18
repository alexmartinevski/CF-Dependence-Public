import CF.P01.RealPrescribedRecursiveRange

/-! Closed parity costs: nearest-coordinate rounding plus the cheapest
parity correction. The empty minimum uses sentinel 1; in positive
dimension radius is exactly the minimum of the coordinate penalties. -/
namespace CF.P01.RealParityRecursiveLaw
open CF.P01.RealParityTransport
noncomputable section

def nearestBit (x : ℝ) : Bool := decide ((1:ℝ)/2 < x)
def nearest {n : ℕ} (q : Fin n → ℝ) : Bits n := fun i => nearestBit (q i)
def baseCost {n : ℕ} (q : Fin n → ℝ) : ℝ := ∑ i, min (q i) (1-q i)
def radius : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 1
  | n+1, q => min |1-2*q 0| (radius n (fun i => q i.succ))
def costPair (a τ : ℝ) (b : Bool) : ℝ × ℝ := if b then (a+τ,a) else (a,a+τ)

theorem radius_nonneg (n : ℕ) (q : Fin n → ℝ) : 0 ≤ radius n q := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact le_min (abs_nonneg _) (ih _)

theorem costPair_step (a τ q : ℝ) (hτ : 0 ≤ τ) (b : Bool) :
    (evenCostStep (costPair a τ b).1 (costPair a τ b).2 q,
      oddCostStep (costPair a τ b).1 (costPair a τ b).2 q) =
    costPair (a+min q (1-q)) (min |1-2*q| τ) (Bool.xor b (nearestBit q)) := by
  by_cases hq : q ≤ (1:ℝ)/2
  · have hb : nearestBit q = false := by
      simp only [nearestBit, decide_eq_false_iff_not, not_lt]
      exact hq
    have ha : |1-2*q| = 1-2*q := abs_of_nonneg (by linarith)
    have hc : min q (1-q) = q := min_eq_left (by linarith)
    cases b <;> simp only [hb,ha,hc,Bool.xor_false,costPair,Bool.false_eq_true,
      ite_false,ite_true] <;> apply Prod.ext <;>
      simp only [evenCostStep,oddCostStep,min_def] <;> split_ifs <;> linarith
  · have hq' : (1:ℝ)/2 < q := lt_of_not_ge hq
    have hb : nearestBit q = true := by
      simp only [nearestBit, decide_eq_true_eq]
      exact hq'
    have ha : |1-2*q| = 2*q-1 := by rw [abs_of_neg (by linarith)]; ring
    have hc : min q (1-q) = 1-q := min_eq_right (by linarith)
    cases b <;> simp only [hb,ha,hc,Bool.xor_true,Bool.not_false,Bool.not_true,costPair,
      Bool.false_eq_true,ite_false,ite_true] <;> apply Prod.ext <;>
      simp only [evenCostStep,oddCostStep,min_def] <;> split_ifs <;> linarith

theorem costs_closed (n : ℕ) (q : Fin n → ℝ) :
    costs n q = costPair (baseCost q) (radius n q) (parity (nearest q)) := by
  induction n with
  | zero => simp [costs,costPair,baseCost,radius,nearest,parity]
  | succ n ih =>
    change (evenCostStep (costs n _).1 (costs n _).2 (q 0),
      oddCostStep (costs n _).1 (costs n _).2 (q 0)) = _
    rw [ih]
    rw [costPair_step _ _ _ (radius_nonneg n _)]
    congr 1
    · unfold baseCost
      rw [Fin.sum_univ_succ]
      exact add_comm _ _

theorem radius_le_coordinate (n : ℕ) (q : Fin n → ℝ) (i : Fin n) :
    radius n q ≤ |1-2*q i| := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact min_le_left _ _
    | succ i => exact le_trans (min_le_right _ _) (ih _ i)

theorem radius_attained (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : ∃ i, radius n q = |1-2*q i| := by
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨0, min_eq_left ?_⟩
      change |1-2*q 0| ≤ 1
      exact abs_le.mpr ⟨by linarith [(hq 0).2],by linarith [(hq 0).1]⟩
    | succ k =>
      obtain ⟨i,hi⟩ := ih (Nat.succ_pos _) (fun i => q i.succ) (fun i => hq i.succ)
      by_cases h : |1-2*q 0| ≤ radius (k+1) (fun i => q i.succ)
      · exact ⟨0,min_eq_left h⟩
      · refine ⟨i.succ, ?_⟩
        change min _ _ = _
        rw [min_eq_right (le_of_not_ge h),hi]

theorem radius_eq_minimum (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (τ : ℝ)
    (hτ : ∀ i, τ ≤ |1-2*q i|) (hatt : ∃ i, τ = |1-2*q i|) : radius n q = τ := by
  obtain ⟨i,hi⟩ := radius_attained n hn q hq
  obtain ⟨j,hj⟩ := hatt
  exact le_antisymm (by rw [hj]; exact radius_le_coordinate n q j)
    (by rw [hi]; exact hτ i)

end
end CF.P01.RealParityRecursiveLaw
#print axioms CF.P01.RealParityRecursiveLaw.costs_closed
#print axioms CF.P01.RealParityRecursiveLaw.radius_eq_minimum
