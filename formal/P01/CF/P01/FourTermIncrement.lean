import CF.P01.FourTermAlgebra
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# P01 A22: exact finite-difference algebra for the four-term expansion

Let u = 1/d and v = 1/(d+1) = u/(1+u).
The finite difference of the four-term polynomial has the exact
leading terms b*u²/2 - b*(b+6)*u³/4, with a literal u^4 factor in
the remainder.  This identity is pure ring algebra.

The separate analytic obligation is to bound the continuous rational
remainder near u=0, and combine it with the existing O(d^-5)
asymptotic of the actual constant; this module does not assert that
obligation as already proved.
-/

namespace CF.P01.FourTermIncrement

noncomputable def coeffOne (b : ℝ) : ℝ := -b / 2
noncomputable def coeffTwo (b : ℝ) : ℝ := b * (b + 4) / 8
noncomputable def coeffThree (b : ℝ) : ℝ :=
  -b * (b ^ 2 + 28 * b + 24) / 48
noncomputable def coeffFour (b : ℝ) : ℝ :=
  b * (b ^ 3 + 112 * b ^ 2 + 624 * b + 192) / 384

noncomputable def fourTermPoly (b u : ℝ) : ℝ :=
  2 + coeffOne b * u + coeffTwo b * u ^ 2 +
    coeffThree b * u ^ 3 + coeffFour b * u ^ 4

/-- Explicit rational remainder for consecutive-parameter differences.
Every denominator is a power of 1+u. -/
noncomputable def shiftRemainder (b u : ℝ) : ℝ :=
  -coeffOne b / (1 + u) +
    coeffTwo b * (3 + 2 * u) / (1 + u) ^ 2 -
    coeffThree b * (3 + 3 * u + u ^ 2) / (1 + u) ^ 3 -
    coeffFour b * u * (4 + 6 * u + 4 * u ^ 2 + u ^ 3) / (1 + u) ^ 4

/-- The leading finite-difference coefficients from the published
four-term expansion, with an exact factor u^4 and no Big-O shortcut. -/
theorem fourTermPoly_shift_exact (b u : ℝ) (hu : 1 + u ≠ 0) :
    fourTermPoly b (u / (1 + u)) - fourTermPoly b u =
      b / 2 * u ^ 2 - b * (b + 6) / 4 * u ^ 3 +
      u ^ 4 * shiftRemainder b u := by
  unfold fourTermPoly shiftRemainder
    coeffOne coeffTwo coeffThree coeffFour
  field_simp [hu]
  ring

open Filter Asymptotics
open scoped Topology

/-- The rational remainder has no singularity at u=0. -/
theorem shiftRemainder_continuousAt_zero (b : ℝ) :
    ContinuousAt (shiftRemainder b) 0 := by
  unfold shiftRemainder
  fun_prop (disch := norm_num)

/-- The *exact polynomial part* of the published increment expansion
has O(u^4) remainder at u=0. This does not yet transfer the previously
accepted O(d^-5) remainder of the actual constant C_d. -/
theorem fourTermPoly_increment_isBigO (b : ℝ) :
    (fun u : ℝ => fourTermPoly b (u / (1 + u)) - fourTermPoly b u -
      (b / 2 * u ^ 2 - b * (b + 6) / 4 * u ^ 3))
      =O[𝓝 (0 : ℝ)] (fun u : ℝ => u ^ 4) := by
  have hr : shiftRemainder b =O[𝓝 (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) :=
    (shiftRemainder_continuousAt_zero b).isBigO
  have hp :
      (fun u : ℝ => u ^ 4 * shiftRemainder b u)
        =O[𝓝 (0 : ℝ)] (fun u : ℝ => u ^ 4) := by
    simpa only [mul_one] using
      ((isBigO_refl (fun u : ℝ => u ^ 4) (𝓝 (0 : ℝ))).mul hr)
  refine hp.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
  change (-1 : ℝ) < u at hu
  have hne : 1 + u ≠ 0 := by linarith
  rw [fourTermPoly_shift_exact b u hne]
  ring

end CF.P01.FourTermIncrement

#print axioms CF.P01.FourTermIncrement.fourTermPoly_shift_exact
