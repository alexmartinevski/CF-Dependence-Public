import CF.P01.RealParityRecursiveLaw

/-! Necessary two-event bounds for an arbitrary finite law. -/
namespace CF.P01.RealParityRecursiveLaw
open CF.P01.RealParityTransport
noncomputable section
variable {S : Type*} [Fintype S]

def eventMass (μ : S → ℝ) (f : S → Bool) : ℝ :=
  ∑ s, if f s = true then μ s else 0

def jointMass (μ : S → ℝ) (f g : S → Bool) (a b : Bool) : ℝ :=
  ∑ s, if f s = a ∧ g s = b then μ s else 0

theorem jointMass_nonneg (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (f g : S → Bool) (a b : Bool) : 0 ≤ jointMass μ f g a b := by
  apply Finset.sum_nonneg
  intro s _
  split_ifs
  · exact hμ s
  · exact le_rfl

theorem jointMass_total (μ : S → ℝ) (f g : S → Bool) :
    jointMass μ f g false false + jointMass μ f g false true +
      jointMass μ f g true false + jointMass μ f g true true = ∑ s, μ s := by
  simp only [jointMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  cases hf : f s <;> cases hg : g s <;> simp [hf,hg]

theorem jointMass_first (μ : S → ℝ) (f g : S → Bool) :
    eventMass μ f = jointMass μ f g true false + jointMass μ f g true true := by
  simp only [eventMass,jointMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  cases hf : f s <;> cases hg : g s <;> simp [hf,hg]

theorem jointMass_second (μ : S → ℝ) (f g : S → Bool) :
    eventMass μ g = jointMass μ f g false true + jointMass μ f g true true := by
  simp only [eventMass,jointMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  cases hf : f s <;> cases hg : g s <;> simp [hf,hg]

theorem jointMass_xor (μ : S → ℝ) (f g : S → Bool) :
    eventMass μ (fun s => Bool.xor (f s) (g s)) =
      jointMass μ f g false true + jointMass μ f g true false := by
  simp only [eventMass,jointMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have point (a b : Bool) (v : ℝ) :
      (if Bool.xor a b = true then v else 0) =
      (if a = false ∧ b = true then v else 0) +
      (if a = true ∧ b = false then v else 0) := by
    cases a <;> cases b <;> simp
  exact point (f s) (g s) (μ s)

theorem event_xor_bounds (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (hs : ∑ s, μ s = 1)
    (f g : S → Bool) :
    |eventMass μ f - eventMass μ g| ≤ eventMass μ (fun s => Bool.xor (f s) (g s)) ∧
    eventMass μ (fun s => Bool.xor (f s) (g s)) ≤ 1-|1-eventMass μ f-eventMass μ g| := by
  apply xor_bounds_of_joint_weights
    (eventMass μ f) (eventMass μ g) (eventMass μ (fun s => Bool.xor (f s) (g s)))
    (jointMass μ f g false false) (jointMass μ f g false true)
    (jointMass μ f g true false) (jointMass μ f g true true)
  · exact jointMass_nonneg μ hμ f g false false
  · exact jointMass_nonneg μ hμ f g false true
  · exact jointMass_nonneg μ hμ f g true false
  · exact jointMass_nonneg μ hμ f g true true
  · rw [jointMass_total, hs]
  · exact jointMass_first μ f g
  · exact jointMass_second μ f g
  · exact jointMass_xor μ f g

end
end CF.P01.RealParityRecursiveLaw
