import CF.P01.RealParityExactRange

/-! Exact clipped parity-cost representation of the attainable interval.
The dimension-zero odd cost is a sentinel 1; geometric identification
with the nearest odd vertex is asserted only in positive dimension. -/
namespace CF.P01.RealParityRecursiveLaw
open CF.P01.RealParityTransport
noncomputable section

def costs : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0,1)
  | n+1, q =>
    let H := costs n (fun i => q i.succ)
    (evenCostStep H.1 H.2 (q 0), oddCostStep H.1 H.2 (q 0))

theorem interval_eq_costs (n : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    interval n q = (oddLower (costs n q).2, oddUpper (costs n q).1) := by
  induction n with
  | zero => simp [interval,costs,oddLower,oddUpper]
  | succ n ih =>
    have h := ih (fun i => q i.succ) (fun i => hq i.succ)
    change (xorLower _ _ _, xorUpper _ _ _) = _
    rw [h]
    apply Prod.ext
    · exact xorLower_eq_oddLower_step _ _ _ (hq 0).1 (hq 0).2
    · exact xorUpper_eq_oddUpper_step _ _ _ (hq 0).1 (hq 0).2

theorem attainable_iff_costs (n : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t : ℝ) :
    (∃ μ : Bits n → ℝ, Law q t μ) ↔
      max 0 (1-(costs n q).2) ≤ t ∧ t ≤ min 1 (costs n q).1 := by
  rw [attainable_iff n q hq t, interval_eq_costs n q hq]
  rfl

end
end CF.P01.RealParityRecursiveLaw
#print axioms CF.P01.RealParityRecursiveLaw.attainable_iff_costs
