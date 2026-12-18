import CF.P01.SaturationRank

/-!
# FORM P01 R62: global finite-vector saturation split

Combine the intrinsic one-coordinate endpoint construction R57 with
the strictly decreasing fractional-coordinate rank R61. Every
strictly fractional coordinate of a saturated vector can be split
into two saturated endpoints, one lying on a cube face at zero and
the other either on the cube face at one or on the angle-sum-pi
boundary. The decomposition is an exact vector convex identity.

This is the analytic termination mechanism for the remaining
probability-mixture construction of the original P01 theorem.
-/

namespace CF.P01

/-- Sum of all other arccos angles, excluding coordinate j. -/
noncomputable def otherAngleSum {d : ℕ}
    (r : Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑ i ∈ (Finset.univ.erase j), Real.arccos (r i)

/-- A single-coordinate update changes the total angle by replacing
    only the selected arccos term. -/
theorem angleSum_replaceCoordinate {d : ℕ}
    (r : Fin d → ℝ) (j : Fin d) (c : ℝ) :
    (∑ i : Fin d, Real.arccos (replaceCoordinate r j c i)) =
      otherAngleSum r j + Real.arccos c := by
  classical
  have hErase :
      (∑ i ∈ (Finset.univ.erase j),
        Real.arccos (replaceCoordinate r j c i)) =
      otherAngleSum r j := by
    unfold otherAngleSum
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [replaceCoordinate, hne]
  calc
    (∑ i : Fin d, Real.arccos (replaceCoordinate r j c i)) =
        (∑ i ∈ (Finset.univ.erase j),
          Real.arccos (replaceCoordinate r j c i)) +
          Real.arccos (replaceCoordinate r j c j) := by
        exact (Finset.sum_erase_add Finset.univ
          (fun i : Fin d => Real.arccos (replaceCoordinate r j c i))
          (Finset.mem_univ j)).symm
    _ = otherAngleSum r j + Real.arccos c := by
      rw [hErase]
      simp [replaceCoordinate]

/-- The total angle of the original vector is its other-angle sum
    plus the selected coordinate's angle. -/
theorem angleSum_otherAngleSum {d : ℕ}
    (r : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, Real.arccos (r i)) =
      otherAngleSum r j + Real.arccos (r j) := by
  have hSame : replaceCoordinate r j (r j) = r := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [replaceCoordinate]
    · simp [replaceCoordinate, hi]
  simpa only [hSame] using
    angleSum_replaceCoordinate r j (r j)

/-- Full geometric recursive step for an arbitrary saturated vector:
    the lower endpoint is saturated and has smaller fractional rank;
    the upper endpoint either has smaller rank or lies on the
    terminal total-angle-pi boundary. -/
theorem saturated_vector_fractional_split
    {d : ℕ} (r : Fin d → ℝ) (j : Fin d)
    (hj0 : 0 < r j) (hj1 : r j < 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    ∃ c w : ℝ,
      0 < c ∧ c ≤ 1 ∧
      0 ≤ w ∧ w ≤ 1 ∧
      (r = fun i => w * replaceCoordinate r j c i +
        (1 - w) * replaceCoordinate r j 0 i) ∧
      Real.pi ≤ (∑ i : Fin d,
        Real.arccos (replaceCoordinate r j 0 i)) ∧
      (fractionalCoordinates (replaceCoordinate r j 0)).card <
        (fractionalCoordinates r).card ∧
      Real.pi ≤ (∑ i : Fin d,
        Real.arccos (replaceCoordinate r j c i)) ∧
      ((c = 1 ∧
        (fractionalCoordinates (replaceCoordinate r j c)).card <
          (fractionalCoordinates r).card) ∨
       ((∑ i : Fin d,
         Real.arccos (replaceCoordinate r j c i)) = Real.pi)) := by
  let B : ℝ := otherAngleSum r j
  have hB : Real.pi ≤ B + Real.arccos (r j) := by
    rw [← angleSum_otherAngleSum r j]
    exact hSat
  obtain ⟨c, w, hc0, hc1, hw0, hw1, hScalar, hZeroSat,
      hUpper⟩ := saturation_coordinate_split B (r j) hj0 hj1 hB
  refine ⟨c, w, hc0, hc1, hw0, hw1,
    coordinate_convex_decomposition r j c w hScalar, ?_, ?_, ?_, ?_⟩
  · rw [angleSum_replaceCoordinate]
    exact hZeroSat
  · exact fractional_rank_decreases_at_zero r j hj0 hj1
  · rcases hUpper with hface | hboundary
    · rw [angleSum_replaceCoordinate, hface.2, Real.arccos_one]
      simpa only [add_zero] using hface.1
    · rw [angleSum_replaceCoordinate, hboundary.2]
  · rcases hUpper with hface | hboundary
    · left
      refine ⟨hface.2, ?_⟩
      rw [hface.2]
      exact fractional_rank_decreases_at_one r j hj0 hj1
    · right
      rw [angleSum_replaceCoordinate]
      exact hboundary.2

end CF.P01

#print axioms CF.P01.angleSum_replaceCoordinate
#print axioms CF.P01.angleSum_otherAngleSum
#print axioms CF.P01.saturated_vector_fractional_split
