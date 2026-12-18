import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# P01 A22: elementary two-event transport for parity probabilities

Rather than importing a parity-polytope theorem, reduce an additional
Bernoulli coordinate to a nonnegative 2-by-2 contingency table.  The
XOR event has a precise interval of achievable probabilities.  The
interval endpoints propagate by a one-dimensional recurrence and match
the exact nearest-vertex parity distances.

These are **general real algebraic lemmas**: the subsequent P01 bridge
will construct finite laws on sign vectors and transport this recurrence
by induction.  No computational certificates and no additional axioms.
-/

namespace CF.P01.RealParityTransport

/-- Every nonnegative 2-by-2 table produces an XOR probability within
the exact pairwise Bernoulli bounds. -/
theorem xor_bounds_of_joint_weights
    (p q r w00 w01 w10 w11 : ℝ)
    (h00 : 0 ≤ w00) (h01 : 0 ≤ w01)
    (h10 : 0 ≤ w10) (h11 : 0 ≤ w11)
    (hSum : w00 + w01 + w10 + w11 = 1)
    (hp : p = w10 + w11) (hq : q = w01 + w11)
    (hr : r = w01 + w10) :
    |p - q| ≤ r ∧ r ≤ 1 - |1 - p - q| := by
  have hLower : |p - q| ≤ r := by
    apply abs_le.mpr
    constructor <;> rw [hp, hq, hr] <;> linarith
  have hUpperAbs : |1 - p - q| ≤ 1 - r := by
    apply abs_le.mpr
    constructor <;> rw [hp, hq, hr] <;> linarith
  exact ⟨hLower, by linarith⟩

/-- Conversely, every XOR probability between the two exact bounds
comes from an explicit nonnegative 2-by-2 table.  In particular no
independence assumption on the two events is made. -/
theorem xor_joint_weights_of_bounds
    (p q r : ℝ)
    (hLower : |p - q| ≤ r)
    (hUpper : r ≤ 1 - |1 - p - q|) :
    ∃ w00 w01 w10 w11 : ℝ,
      0 ≤ w00 ∧ 0 ≤ w01 ∧ 0 ≤ w10 ∧ 0 ≤ w11 ∧
      w00 + w01 + w10 + w11 = 1 ∧
      p = w10 + w11 ∧ q = w01 + w11 ∧
      r = w01 + w10 := by
  have hDiff := abs_le.mp hLower
  have hUpperAbs : |1 - p - q| ≤ 1 - r := by linarith
  have hSum := abs_le.mp hUpperAbs
  refine ⟨(2 - p - q - r) / 2,
    (q - p + r) / 2,
    (p - q + r) / 2,
    (p + q - r) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith

/-- The scalar minimum XOR probability when the old parity probability
can vary over the interval [lo,hi]. The exact expression is the
distance to that interval and requires no probability construction. -/
noncomputable def xorLower (lo hi q : ℝ) : ℝ :=
  max 0 (max (lo - q) (q - hi))

/-- The analogous scalar maximum XOR probability. -/
noncomputable def xorUpper (lo hi q : ℝ) : ℝ :=
  1 - max 0 (max (lo - (1 - q)) ((1 - q) - hi))

/-- Upper odd-parity probability is min(1,distance to even vertices).
Lower odd-parity probability is max(0,1-distance to odd vertices). -/
noncomputable def oddLower (hOdd : ℝ) : ℝ := max 0 (1 - hOdd)
noncomputable def oddUpper (hEven : ℝ) : ℝ := min 1 hEven

/-- Distances to even/odd parity vertices obey a minimum-of-two-costs
recurrence upon adjoining one coordinate of Bernoulli mean q. -/
noncomputable def evenCostStep (hEven hOdd q : ℝ) : ℝ :=
  min (hEven + q) (hOdd + (1 - q))

noncomputable def oddCostStep (hEven hOdd q : ℝ) : ℝ :=
  min (hOdd + q) (hEven + (1 - q))

/-- Exact compatibility of the lower XOR endpoint with the nearest
odd-vertex parity-cost recursion, including the clipped cases. -/
theorem xorLower_eq_oddLower_step
    (hEven hOdd q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    xorLower (oddLower hOdd) (oddUpper hEven) q =
      oddLower (oddCostStep hEven hOdd q) := by
  simp only [xorLower, oddLower, oddUpper, oddCostStep, min_def, max_def]
  split_ifs <;> linarith

/-- Exact compatibility of the upper XOR endpoint with the nearest
even-vertex parity-cost recursion, including endpoint ties. -/
theorem xorUpper_eq_oddUpper_step
    (hEven hOdd q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    xorUpper (oddLower hOdd) (oddUpper hEven) q =
      oddUpper (evenCostStep hEven hOdd q) := by
  simp only [xorUpper, oddLower, oddUpper, evenCostStep, min_def, max_def]
  split_ifs <;> linarith

end CF.P01.RealParityTransport

#print axioms CF.P01.RealParityTransport.xor_bounds_of_joint_weights
#print axioms CF.P01.RealParityTransport.xor_joint_weights_of_bounds
#print axioms CF.P01.RealParityTransport.xorLower_eq_oddLower_step
#print axioms CF.P01.RealParityTransport.xorUpper_eq_oddUpper_step
