import CF.P01.SaturationStructural

/-!
# FORM P01 R65: finite atomic encoding of the angle-pi boundary law

At a prescribed phase vector with total angle exactly pi, the two
common-sign atoms already proved in R56 can be encoded directly
as a two-atom saturated finite witness. This is the base case
needed to apply R64's structural sufficiency theorem to the
finite-convex-law predicate. No approximation or search is used.
-/

namespace CF.P01

/-- The two common-sign phase configurations, indexed by Fin 2. -/
noncomputable def boundaryAtom {d : ℕ}
    (θ : Fin d → ℝ) (k : Fin 2) (i : Fin d) : ℂ :=
  if k = 0 then angularPhase (θ i) else angularPhase (-θ i)

/-- Every coordinate of either boundary atom is a unit complex phase. -/
theorem boundaryAtom_norm_one {d : ℕ}
    (θ : Fin d → ℝ) (k : Fin 2) (i : Fin d) :
    ‖boundaryAtom θ k i‖ = 1 := by
  unfold boundaryAtom
  split_ifs <;> simp [angularPhase, Complex.norm_exp]

/-- At total angle pi, both atoms have product -1 pointwise. -/
theorem boundaryAtom_product_neg_one {d : ℕ}
    (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi)
    (k : Fin 2) :
    (∏ i : Fin d, boundaryAtom θ k i) = (-1 : ℂ) := by
  by_cases hk : k = 0
  · simp only [boundaryAtom, if_pos hk]
    rw [angularPhase_prod, hSum]
    exact angularPhase_pi
  · simp only [boundaryAtom, if_neg hk]
    rw [angularPhase_prod, Finset.sum_neg_distrib, hSum]
    exact angularPhase_neg_pi

/-- Two equal positive weights give total mass one. -/
theorem boundaryWeights_sum :
    (∑ k : Fin 2, (1 / 2 : ℝ)) = 1 := by
  norm_num [Fin.sum_univ_two]

/-- Every normalized angle-sum-pi vector has an explicit finite
    two-atom saturated law with the correct cosine means. -/
noncomputable def boundaryFiniteWitness {d : ℕ}
    (θ : Fin d → ℝ)
    (hSum : (∑ i : Fin d, θ i) = Real.pi) :
    SaturatedFiniteWitness (fun i => Real.cos (θ i)) := by
  refine {
    n := 2,
    weight := fun _ => (1 / 2 : ℝ),
    atom := boundaryAtom θ,
    weight_nonneg := ?_,
    weight_sum := ?_,
    unit_norm := ?_,
    product_neg_one := ?_,
    marginal := ?_
  }
  · intro k
    norm_num
  · exact boundaryWeights_sum
  · intro k i
    exact boundaryAtom_norm_one θ k i
  · intro k
    exact boundaryAtom_product_neg_one θ hSum k
  · intro i
    simp only [Fin.sum_univ_two]
    change
      (((1 / 2 : ℝ) : ℂ) * boundaryAtom θ 0 i +
        ((1 / 2 : ℝ) : ℂ) * boundaryAtom θ 1 i) =
        (Real.cos (θ i) : ℂ)
    have h0 : boundaryAtom θ 0 i = angularPhase (θ i) := by
      simp [boundaryAtom]
    have h1 : boundaryAtom θ 1 i = angularPhase (-(θ i)) := by
      simp [boundaryAtom]
    rw [h0, h1]
    calc
      (((1 / 2 : ℝ) : ℂ) * angularPhase (θ i) +
        ((1 / 2 : ℝ) : ℂ) * angularPhase (-(θ i))) =
          (angularPhase (θ i) + angularPhase (-(θ i))) / 2 := by
        push_cast
        ring
      _ = (Real.cos (θ i) : ℂ) :=
        angularPhase_average (θ i)

end CF.P01

#print axioms CF.P01.boundaryAtom_norm_one
#print axioms CF.P01.boundaryAtom_product_neg_one
#print axioms CF.P01.boundaryWeights_sum
