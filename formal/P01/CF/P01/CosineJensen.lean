import CF.P01.ChebyshevThirdNorm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# FORM P01 R82 — uniform Jensen inequality for first-quadrant cosines

This is the second half of the proposed equal-angle reduction for
P01's universal constant. It applies to every finite dimension d>=1
and arbitrary nonnegative angles theta_i<=pi/2. Unlike a numerical
optimization certificate, the argument invokes strict concavity of
cosine and finite Jensen with exact rational-uniform weights.

Source: P01 cor:critical / thm:Cd, source SHA256
abab8c028c8071f544fb89bf78e5a2bebc3d1902d5be4d9f35f15f75cd4613db.
-/

namespace CF.P01

/-- The d equal weights sum to one, also for d=1. -/
theorem uniform_cosine_weights_sum {d : ℕ} (hd : 0 < d) :
    (∑ _i : Fin d, (1 / (d : ℝ))) = 1 := by
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  calc
    (∑ _i : Fin d, (1 / (d : ℝ))) =
        (d : ℝ) * (1 / (d : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_one_div_cancel hn

/-- Finite Jensen for the strictly concave cosine on the first quadrant.
    Using uniform nonnegative weights is sufficient; no log cosine is used. -/
theorem cosine_uniform_jensen
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∑ i : Fin d, (1 / (d : ℝ)) * Real.cos (θ i)) ≤
      Real.cos (∑ i : Fin d, (1 / (d : ℝ)) * θ i) := by
  have hc : ConcaveOn ℝ
      (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) Real.cos :=
    strictConcaveOn_cos_Icc.concaveOn
  have hweights : (∑ i : Fin d, (1 / (d : ℝ))) = 1 :=
    uniform_cosine_weights_sum hd
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ (1 / (d : ℝ)) := by
    intro i hi
    positivity
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      θ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro i hi
    rcases hθ i with ⟨h0, h1⟩
    exact ⟨by linarith, h1⟩
  simpa only [smul_eq_mul] using
    (hc.le_map_sum (t := Finset.univ)
      (w := fun _ : Fin d => (1 / (d : ℝ)))
      (p := θ) hnonneg hweights hmem)

/-- Normalized form of the Jensen inequality, suitable for P01.
    The two denominators are the exact dimension d, not a fitted constant. -/
theorem cosine_uniform_mean_le
    {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2) :
    (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) ≤
      Real.cos ((∑ i : Fin d, θ i) / (d : ℝ)) := by
  have hj := cosine_uniform_jensen hd θ hθ
  have hL :
      (∑ i : Fin d, (1 / (d : ℝ)) * Real.cos (θ i)) =
        (∑ i : Fin d, Real.cos (θ i)) / (d : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  have hR :
      (∑ i : Fin d, (1 / (d : ℝ)) * θ i) =
        (∑ i : Fin d, θ i) / (d : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  rw [← hL, ← hR]
  exact hj

end CF.P01

#print axioms CF.P01.uniform_cosine_weights_sum
#print axioms CF.P01.cosine_uniform_jensen
#print axioms CF.P01.cosine_uniform_mean_le
