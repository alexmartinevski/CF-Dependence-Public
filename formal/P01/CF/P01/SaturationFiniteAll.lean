import CF.P01.SaturationFiniteCube

/-!
# P01 R71: saturated cube vertices contain two zero means

If every prescribed marginal mean belongs to {0,1}, the sum of the
arccos angles is (pi/2) times the number of zero coordinates.
Consequently total angle >= pi forces at least two zero means.
The parity finite witness of R70 then applies, and the well-founded
convex generation of R64 produces an atomic witness for every
saturated prescribed mean vector.

The final realization of a general weighted atomic witness as a
genuine probability measure is a separate analytic step.
-/

namespace CF.P01

/-- A mean vector in [0,1]^d with no fractional coordinates has
    only zero and one coordinates. -/
theorem zero_or_one_of_fractional_rank_zero
    {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hRank : (fractionalCoordinates v).card = 0) :
    ∀ i : Fin d, v i = 0 ∨ v i = 1 := by
  classical
  have hEmpty : fractionalCoordinates v = ∅ :=
    Finset.card_eq_zero.mp hRank
  intro i
  by_cases hi : v i = 0
  · exact Or.inl hi
  · right
    have hPos : 0 < v i := lt_of_le_of_ne (hv i).1 (Ne.symm hi)
    have hNot : ¬ v i < 1 := by
      intro hLt
      have hMem : i ∈ fractionalCoordinates v :=
        fractionalCoordinates_mem v i hPos hLt
      rw [hEmpty] at hMem
      simpa using hMem
    exact le_antisymm (hv i).2 (le_of_not_gt hNot)

/-- The source angle sum on a binary mean vector counts zero
    coordinates, with exact natural coefficient pi/2. -/
theorem binary_mean_angle_sum
    {d : ℕ} (v : Fin d → ℝ)
    (hBinary : ∀ i : Fin d, v i = 0 ∨ v i = 1) :
    (∑ i : Fin d, Real.arccos (v i)) =
      ((Finset.univ.filter (fun i : Fin d => v i = 0)).card : ℝ) *
        (Real.pi / 2) := by
  classical
  calc
    (∑ i : Fin d, Real.arccos (v i)) =
        ∑ i : Fin d,
          if v i = 0 then Real.pi / 2 else (0 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases hBinary i with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = ((Finset.univ.filter (fun i : Fin d => v i = 0)).card : ℝ) *
          (Real.pi / 2) := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]

/-- At saturation there must be at least two zero coordinates.
    This is a consequence of geometry, not an extra assumption. -/
theorem saturated_binary_has_two_zeros
    {d : ℕ} (v : Fin d → ℝ)
    (hBinary : ∀ i : Fin d, v i = 0 ∨ v i = 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (v i))) :
    ∃ i0 i1 : Fin d, v i0 = 0 ∧ v i1 = 0 ∧ i1 ≠ i0 := by
  classical
  let z : Finset (Fin d) :=
    Finset.univ.filter (fun i : Fin d => v i = 0)
  have hSum :
      (∑ i : Fin d, Real.arccos (v i)) =
        (z.card : ℝ) * (Real.pi / 2) := by
    exact binary_mean_angle_sum v hBinary
  have hCard : 1 < z.card := by
    by_contra hn
    have hCardLe : z.card ≤ 1 := by omega
    have hCardReal : (z.card : ℝ) ≤ 1 := by exact_mod_cast hCardLe
    rw [hSum] at hSat
    nlinarith [Real.pi_pos]
  obtain ⟨i0, hz0, i1, hz1, hne⟩ :=
    Finset.one_lt_card.mp hCard
  have hi0 : v i0 = 0 := by
    simpa only [z, Finset.mem_filter, Finset.mem_univ, true_and]
      using hz0
  have hi1 : v i1 = 0 := by
    simpa only [z, Finset.mem_filter, Finset.mem_univ, true_and]
      using hz1
  exact ⟨i0, i1, hi0, hi1, hne.symm⟩

/-- The cube-vertex assumption in the saturation recursion is
    fully discharged from the actual parity finite law. -/
theorem saturatedFinite_cube_vertex
    {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (v i)))
    (hRank : (fractionalCoordinates v).card = 0) :
    Nonempty (SaturatedFiniteWitness v) := by
  classical
  have hBinary := zero_or_one_of_fractional_rank_zero v hv hRank
  obtain ⟨i0, i1, h0, h1, hne⟩ :=
    saturated_binary_has_two_zeros v hBinary hSat
  have hvEq : (fun i : Fin d =>
      if v i = 0 then (0 : ℝ) else 1) = v := by
    funext i
    rcases hBinary i with hi0 | hi1
    · simp [hi0]
    · simp [hi1]
  rw [← hvEq]
  exact saturatedCubeFinite_of_two_zero_indices
    (fun i : Fin d => v i = 0) i0 i1 h0 h1 hne

/-- Main analytic saturation result at the finite atomic level:
    every saturated prescribed mean vector has a witness. -/
theorem saturatedFinite_all_means
    {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    Nonempty (SaturatedFiniteWitness r) := by
  apply saturatedFinite_of_cube_vertices r ?_ hr hSat
  intro v hv hVSat hRank
  exact saturatedFinite_cube_vertex v hv hVSat hRank

end CF.P01

#print axioms CF.P01.zero_or_one_of_fractional_rank_zero
#print axioms CF.P01.binary_mean_angle_sum
#print axioms CF.P01.saturated_binary_has_two_zeros
#print axioms CF.P01.saturatedFinite_cube_vertex
#print axioms CF.P01.saturatedFinite_all_means
