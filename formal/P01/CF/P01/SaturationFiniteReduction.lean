import CF.P01.SaturationFiniteBoundary

/-!
# FORM P01 R66: the saturation theorem reduced to finite cube vertices

The finite-witness predicate is closed under every convex mixture by
R63, and includes the entire angle-sum-pi boundary by R65.
The generic strong-induction theorem R64 therefore shows that a
single remaining base lemma for saturated 0/1 cube vertices suffices
for the entire saturated domain. This is the explicit, reusable
structural reduction needed to join R60's parity construction.

The cube-vertex base is kept as a hypothesis here. No assertion
of the full source theorem is made until it is discharged and the
finite witness is realized by an actual probability measure.
-/

namespace CF.P01

/-- All normalized saturated boundary vectors have exact
    finite atomic phase witnesses. -/
theorem saturatedFinite_boundary
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hBoundary : (∑ i : Fin d, Real.arccos (r i)) = Real.pi) :
    Nonempty (SaturatedFiniteWitness r) := by
  let θ : Fin d → ℝ := fun i => Real.arccos (r i)
  have hCos : (fun i : Fin d => Real.cos (θ i)) = r := by
    funext i
    dsimp [θ]
    exact Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  rw [← hCos]
  exact ⟨boundaryFiniteWitness θ hBoundary⟩

/-- Finite saturated laws are stable under real convex mixing. -/
theorem saturatedFinite_convex
    {d : ℕ} (r s : Fin d → ℝ) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hr : Nonempty (SaturatedFiniteWitness r))
    (hs : Nonempty (SaturatedFiniteWitness s)) :
    Nonempty (SaturatedFiniteWitness
      (fun i => w * r i + (1 - w) * s i)) := by
  obtain ⟨A⟩ := hr
  obtain ⟨B⟩ := hs
  exact ⟨A.mix B w hw0 hw1⟩

/-- All saturated finite-witness existence reduces exactly to
    the cube-vertex base. The full geometric induction and
    mixture closure are incorporated, not postulated. -/
theorem saturatedFinite_of_cube_vertices
    {d : ℕ} (r : Fin d → ℝ)
    (hCube : ∀ v : Fin d → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      Real.pi ≤ (∑ i : Fin d, Real.arccos (v i)) →
      (fractionalCoordinates v).card = 0 →
      Nonempty (SaturatedFiniteWitness v))
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    Nonempty (SaturatedFiniteWitness r) := by
  exact saturated_convex_generation
    (Good := fun v => Nonempty (SaturatedFiniteWitness v))
    hCube saturatedFinite_boundary
    (fun a b w hw0 hw1 ha hb =>
      saturatedFinite_convex a b w hw0 hw1 ha hb)
    r hr hSat

end CF.P01

#print axioms CF.P01.saturatedFinite_boundary
#print axioms CF.P01.saturatedFinite_convex
#print axioms CF.P01.saturatedFinite_of_cube_vertices
