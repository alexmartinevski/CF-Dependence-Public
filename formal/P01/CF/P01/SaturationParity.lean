import CF.P01.SaturationSlice

/-!
# P01 R58 — finite-sign parity construction, cube-vertex algebra

For any finite nonempty index type, one can choose unit-circle signs
on a finite Boolean product so that their product is constantly -1.
The distinguished coordinate is minus the product of all other signs.
This is the algebraic core of the saturated cube-vertex witness.
The probability measure, marginal mean zero and ambient embedding
are separate logical steps.

No enumeration of states and no numerical certificates.
-/

namespace CF.P01

/-- A fair Boolean state interpreted as a complex sign. -/
def paritySign (b : Bool) : ℂ := if b then 1 else -1

theorem paritySign_sq (b : Bool) :
    paritySign b * paritySign b = 1 := by
  cases b <;> norm_num [paritySign]

theorem paritySign_norm (b : Bool) :
    ‖paritySign b‖ = 1 := by
  cases b <;> simp [paritySign]

/-- Product of all signs except the distinguished coordinate. -/
noncomputable def parityAux
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) : ℂ :=
  ∏ i : ι, (if i = i0 then (1 : ℂ) else paritySign (b i))

theorem parityAux_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) :
    parityAux i0 b * parityAux i0 b = 1 := by
  unfold parityAux
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  by_cases h : i = i0
  · simp [h]
  · simpa [h] using paritySign_sq (b i)

theorem parityAux_norm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) :
    ‖parityAux i0 b‖ = 1 := by
  have h := congrArg norm (parityAux_sq i0 b)
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg (parityAux i0 b)]

/-- A parity-constrained vector of complex unit signs. -/
noncomputable def parityCoupling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) (i : ι) : ℂ :=
  if i = i0 then -parityAux i0 b else paritySign (b i)

theorem parityCoupling_norm_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) (i : ι) :
    ‖parityCoupling i0 b i‖ = 1 := by
  by_cases h : i = i0
  · simp [parityCoupling, h, parityAux_norm_one]
  · simp [parityCoupling, h, paritySign_norm]

/-- The product is literally -1 at each atom, for any finite number
    of sign coordinates; this is not merely an expectation identity. -/
theorem parityCoupling_product_neg_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (b : ι → Bool) :
    (∏ i : ι, parityCoupling i0 b i) = (-1 : ℂ) := by
  let Q : ℂ := parityAux i0 b
  have hQ : Q * Q = 1 := parityAux_sq i0 b
  calc
    (∏ i : ι, parityCoupling i0 b i) =
        (∏ i : ι,
          (if i = i0 then -Q else (1 : ℂ)) *
          (if i = i0 then (1 : ℂ) else paritySign (b i))) := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases h : i = i0
        · simp [parityCoupling, h, Q]
        · simp [parityCoupling, h]
    _ = (∏ i : ι, if i = i0 then -Q else (1 : ℂ)) * Q := by
      rw [Finset.prod_mul_distrib]
      rfl
    _ = (-Q) * Q := by
      rw [Fintype.prod_ite_eq']
    _ = (-1 : ℂ) := by
      calc
        (-Q) * Q = -(Q * Q) := by ring
        _ = -1 := by rw [hQ]

end CF.P01

#print axioms CF.P01.paritySign_sq
#print axioms CF.P01.paritySign_norm
#print axioms CF.P01.parityAux_sq
#print axioms CF.P01.parityAux_norm_one
#print axioms CF.P01.parityCoupling_norm_one
#print axioms CF.P01.parityCoupling_product_neg_one
