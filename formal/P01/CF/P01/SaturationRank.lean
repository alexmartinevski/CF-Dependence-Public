import CF.P01.SaturationCubeVertex

/-!
# FORM P01 R61: a well-founded rank for saturated convex splitting

The scientific P01 saturation proof (lines 169-177) recursively
splits fractional coordinates and claims finite termination.
This module supplies the exact progress measure: the number of
coordinates strictly between zero and one. Replacing a fractional
coordinate by either cube-face endpoint 0 or 1 lowers this number.

The trigonometric cap from R57 is handled separately:
if the cap is less than one, it lies on the terminal angle-sum-pi
boundary; otherwise it is the face endpoint 1.
These facts provide the well-founded geometric recursion mechanism.
-/

namespace CF.P01

/-- Replace one coordinate of a real vector. -/
def replaceCoordinate {ι : Type*} [DecidableEq ι]
    (r : ι → ℝ) (j : ι) (c : ℝ) : ι → ℝ :=
  fun i => if i = j then c else r i

/-- The finite set of strictly fractional mean coordinates. -/
noncomputable def fractionalCoordinates
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) :
    Finset ι :=
  Finset.univ.filter (fun i => 0 < r i ∧ r i < 1)

/-- Replacing a coordinate with zero deletes it from the
    fractional set and leaves every other membership unchanged. -/
theorem fractionalCoordinates_replace_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι) :
    fractionalCoordinates (replaceCoordinate r j 0) =
      (fractionalCoordinates r).erase j := by
  classical
  ext i
  simp only [fractionalCoordinates, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase]
  by_cases h : i = j
  · subst i
    simp [replaceCoordinate]
  · simp [replaceCoordinate, h]

/-- Likewise, replacing a coordinate with one deletes it. -/
theorem fractionalCoordinates_replace_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι) :
    fractionalCoordinates (replaceCoordinate r j 1) =
      (fractionalCoordinates r).erase j := by
  classical
  ext i
  simp only [fractionalCoordinates, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase]
  by_cases h : i = j
  · subst i
    simp [replaceCoordinate]
  · simp [replaceCoordinate, h]

/-- A fractional coordinate is a member of the progress set. -/
theorem fractionalCoordinates_mem
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι)
    (hj0 : 0 < r j) (hj1 : r j < 1) :
    j ∈ fractionalCoordinates r := by
  classical
  simp [fractionalCoordinates, hj0, hj1]

/-- Setting a fractional coordinate to zero strictly decreases
    the rank. -/
theorem fractional_rank_decreases_at_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι)
    (hj0 : 0 < r j) (hj1 : r j < 1) :
    (fractionalCoordinates (replaceCoordinate r j 0)).card <
      (fractionalCoordinates r).card := by
  rw [fractionalCoordinates_replace_zero]
  exact Finset.card_erase_lt_of_mem
    (fractionalCoordinates_mem r j hj0 hj1)

/-- Setting a fractional coordinate to one also strictly
    decreases the rank. -/
theorem fractional_rank_decreases_at_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (j : ι)
    (hj0 : 0 < r j) (hj1 : r j < 1) :
    (fractionalCoordinates (replaceCoordinate r j 1)).card <
      (fractionalCoordinates r).card := by
  rw [fractionalCoordinates_replace_one]
  exact Finset.card_erase_lt_of_mem
    (fractionalCoordinates_mem r j hj0 hj1)

/-- At the vector level the one-coordinate scalar split is a
    genuine convex decomposition, not merely a statement about
    the selected coordinate. -/
theorem coordinate_convex_decomposition
    {ι : Type*} [DecidableEq ι]
    (r : ι → ℝ) (j : ι) (c w : ℝ)
    (hj : r j = w * c + (1 - w) * 0) :
    r = (fun i => w * replaceCoordinate r j c i +
      (1 - w) * replaceCoordinate r j 0 i) := by
  funext i
  by_cases hi : i = j
  · subst i
    simpa [replaceCoordinate] using hj
  · simp only [replaceCoordinate, if_neg hi]
    ring

end CF.P01

#print axioms CF.P01.fractionalCoordinates_replace_zero
#print axioms CF.P01.fractionalCoordinates_replace_one
#print axioms CF.P01.fractionalCoordinates_mem
#print axioms CF.P01.fractional_rank_decreases_at_zero
#print axioms CF.P01.fractional_rank_decreases_at_one
#print axioms CF.P01.coordinate_convex_decomposition
