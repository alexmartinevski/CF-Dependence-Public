import CF.P01.RealParityFiniteLift
import CF.P01.RealParityTransport

/-! Exact attainable XOR interval while retaining the entire old finite law. -/
namespace CF.P01.RealParityFiniteLift
noncomputable section
variable {S : Type*} [Fintype S]

theorem liftedMass_event (μ : S → ℝ) (p : S → Bool) (w : Bool → Bool → ℝ)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = rowMass μ p a)
    (a b : Bool) :
    (∑ z : S × Bool, if p z.1 = a ∧ z.2 = b then liftedMass μ p w z else 0) =
      w a b := by
  rw [Fintype.sum_prod_type]
  have hpoint (s : S) :
      (∑ c : Bool, if p s = a ∧ c = b then liftedMass μ p w (s,c) else 0) =
        if p s = a then liftedMass μ p w (s,b) else 0 := by
    by_cases h : p s = a <;> simp [h]
  simp_rw [hpoint]
  exact liftedMass_table μ p w hw hrow a b

theorem exists_xor_extension (μ : S → ℝ) (p : S → Bool)
    (hμ : ∀ s, 0 ≤ μ s) (hsum : ∑ s, μ s = 1)
    (q t : ℝ) (hl : |rowMass μ p true - q| ≤ t)
    (hu : t ≤ 1 - |1 - rowMass μ p true - q|) :
    ∃ ν : S × Bool → ℝ,
      (∀ z, 0 ≤ ν z) ∧ (∑ z, ν z) = 1 ∧
      (∀ s, ∑ b, ν (s,b) = μ s) ∧
      (∑ z, if z.2 = true then ν z else 0) = q ∧
      (∑ z, if Bool.xor (p z.1) z.2 = true then ν z else 0) = t := by
  obtain ⟨w00,w01,w10,w11,h00,h01,h10,h11,hws,hp,hq,ht⟩ :=
    CF.P01.RealParityTransport.xor_joint_weights_of_bounds _ q t hl hu
  let w : Bool → Bool → ℝ := fun a b => if a then (if b then w11 else w10)
    else (if b then w01 else w00)
  have hw : ∀ a b, 0 ≤ w a b := by intro a b; cases a <;> cases b <;> assumption
  have hr : rowMass μ p false + rowMass μ p true = 1 := by
    rw [rowMass, rowMass, ← Finset.sum_add_distrib]
    calc
      _ = ∑ s, μ s := by
        apply Finset.sum_congr rfl
        intro s _
        cases h : p s <;> simp [h]
      _ = 1 := hsum
  have hrow : ∀ a, ∑ b, w a b = rowMass μ p a := by
    intro a
    cases a <;> simp [w] <;> linarith
  let ν := liftedMass μ p w
  have he := liftedMass_event μ p w hw hrow
  refine ⟨ν, liftedMass_nonneg μ p w hμ hw, liftedMass_sum μ p w hsum hrow,
    liftedMass_marginal μ p w hrow, ?_, ?_⟩
  · have point (z : S × Bool) :
        (if z.2 = true then ν z else 0) =
        (if p z.1 = false ∧ z.2 = true then ν z else 0) +
        (if p z.1 = true ∧ z.2 = true then ν z else 0) := by
      rcases z with ⟨s,b⟩
      cases h : p s <;> cases b <;> simp [h]
    simp_rw [point]
    rw [Finset.sum_add_distrib]
    change (∑ z, if p z.1 = false ∧ z.2 = true then liftedMass μ p w z else 0) +
      (∑ z, if p z.1 = true ∧ z.2 = true then liftedMass μ p w z else 0) = q
    rw [he false true, he true true]
    simpa [w] using hq.symm
  · have point (z : S × Bool) :
        (if Bool.xor (p z.1) z.2 = true then ν z else 0) =
        (if p z.1 = false ∧ z.2 = true then ν z else 0) +
        (if p z.1 = true ∧ z.2 = false then ν z else 0) := by
      rcases z with ⟨s,b⟩
      cases h : p s <;> cases b <;> simp [h]
    simp_rw [point]
    rw [Finset.sum_add_distrib]
    change (∑ z, if p z.1 = false ∧ z.2 = true then liftedMass μ p w z else 0) +
      (∑ z, if p z.1 = true ∧ z.2 = false then liftedMass μ p w z else 0) = t
    rw [he false true, he true false]
    simpa [w] using ht.symm

end
end CF.P01.RealParityFiniteLift
#print axioms CF.P01.RealParityFiniteLift.exists_xor_extension
