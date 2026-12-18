import CF.P01.SaturationFiniteMix

/-!
# FORM P01 R64: structural sufficiency by well-founded saturation splitting

The P01 source states that angle-boundary points and saturated cube
vertices generate the entire saturated domain by convex splitting.
This module proves the general structural result for ANY predicate
Good on real mean vectors satisfying three intrinsic conditions:

(1) Good holds at every saturated cube vertex (fractional rank zero).
(2) Good holds at the angle-sum-pi boundary.
(3) Good is closed under real convex combinations.

Then Good holds at EVERY saturated vector in [0,1]^d.

The proof is a strong induction on the number of fractional
coordinates, using the exact vector splitting theorem R62. This is a
standalone analytic general principle, not a finite enumeration.
To conclude the full original P01 source theorem, the witness
predicate still needs to be linked to the R56/R60 base laws and
the R63 finite-mixture operation.
-/

namespace CF.P01

/-- Any convexly stable property containing every admissible cube
    vertex and every angle-sum-pi point holds throughout the
    saturated region. The proof is genuinely well-founded. -/
theorem saturated_convex_generation
    {d : ℕ} (Good : (Fin d → ℝ) → Prop)
    (hCube : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      Real.pi ≤ (∑ i : Fin d, Real.arccos (r i)) →
      (fractionalCoordinates r).card = 0 → Good r)
    (hBoundary : ∀ r : Fin d → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      (∑ i : Fin d, Real.arccos (r i)) = Real.pi → Good r)
    (hConvex : ∀ (a b : Fin d → ℝ) (w : ℝ),
      0 ≤ w → w ≤ 1 → Good a → Good b →
      Good (fun i => w * a i + (1 - w) * b i))
    (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hSat : Real.pi ≤ (∑ i : Fin d, Real.arccos (r i))) :
    Good r := by
  classical
  have hMain : ∀ n : ℕ, ∀ v : Fin d → ℝ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      Real.pi ≤ (∑ i : Fin d, Real.arccos (v i)) →
      (fractionalCoordinates v).card = n →
      Good v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro v hv hvsat hRank
        by_cases hEq : (∑ i : Fin d, Real.arccos (v i)) = Real.pi
        · exact hBoundary v hv hEq
        by_cases hn : n = 0
        · exact hCube v hv hvsat (hRank.trans hn)
        have hNonempty : (fractionalCoordinates v).Nonempty :=
          Finset.card_pos.mp (by rw [hRank]; exact Nat.pos_of_ne_zero hn)
        obtain ⟨j, hj⟩ := hNonempty
        have hjFractional : 0 < v j ∧ v j < 1 := by
          simpa only [fractionalCoordinates, Finset.mem_filter,
            Finset.mem_univ, true_and] using hj
        have hj0 : 0 < v j := hjFractional.1
        have hj1 : v j < 1 := hjFractional.2
        obtain ⟨c, w, hc0, hc1, hw0, hw1, hSplit,
          hSat0, hRank0, hSatC, hCase⟩ :=
          saturated_vector_fractional_split v j hj0 hj1 hvsat
        let v0 : Fin d → ℝ := replaceCoordinate v j 0
        let vc : Fin d → ℝ := replaceCoordinate v j c
        have hBound0 : ∀ i, 0 ≤ v0 i ∧ v0 i ≤ 1 := by
          intro i
          by_cases hi : i = j
          · subst i
            simp [v0, replaceCoordinate]
          · simpa [v0, replaceCoordinate, hi] using hv i
        have hBoundC : ∀ i, 0 ≤ vc i ∧ vc i ≤ 1 := by
          intro i
          by_cases hi : i = j
          · subst i
            simpa [vc, replaceCoordinate] using
              (show 0 ≤ c ∧ c ≤ 1 from ⟨hc0.le, hc1⟩)
          · simpa [vc, replaceCoordinate, hi] using hv i
        have hRank0lt : (fractionalCoordinates v0).card < n := by
          simpa only [v0, hRank] using hRank0
        have hGood0 : Good v0 :=
          ih (fractionalCoordinates v0).card hRank0lt
            v0 hBound0 hSat0 rfl
        have hGoodC : Good vc := by
          rcases hCase with ⟨hface, hRankC⟩ | hOnBoundary
          · have hRankClt : (fractionalCoordinates vc).card < n := by
              simpa only [vc, hRank] using hRankC
            exact ih (fractionalCoordinates vc).card hRankClt
              vc hBoundC hSatC rfl
          · exact hBoundary vc hBoundC hOnBoundary
        have hMix : Good (fun i => w * vc i + (1 - w) * v0 i) :=
          hConvex vc v0 w hw0 hw1 hGoodC hGood0
        change v = (fun i => w * vc i + (1 - w) * v0 i) at hSplit
        rw [hSplit]
        exact hMix
  exact hMain (fractionalCoordinates r).card r hr hSat rfl

end CF.P01

#print axioms CF.P01.saturated_convex_generation
