import CF.P01.RealParityEvents

/-! The recursively computed interval is the exact attainable parity range. -/
namespace CF.P01.RealParityRecursiveLaw
open CF.P01.RealParityTransport
noncomputable section

theorem law_in_interval (n : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t : ℝ) (μ : Bits n → ℝ) (h : Law q t μ) :
    (interval n q).1 ≤ t ∧ t ≤ (interval n q).2 := by
  induction n generalizing t with
  | zero =>
    have ht : (0 : ℝ) = t := by simpa [parity] using h.odd
    rw [← ht]
    simp [interval]
  | succ n ih =>
    let e := splitEquiv n
    let ν : Bits n × Bool → ℝ := fun z => μ (e.symm z)
    let ρ : Bits n → ℝ := fun s => ∑ b, ν (s,b)
    have hm (s : Bits n) : ∑ b, ν (s,b) = ρ s := rfl
    have hold (f : Bits n → Bool) :
        eventMass μ (fun s => f (fun i => s i.succ)) = eventMass ρ f := by
      calc
        _ = ∑ z : Bits n × Bool, if f z.1 = true then ν z else 0 := by
          apply Fintype.sum_equiv e
          intro s
          simp only [ν, Equiv.symm_apply_apply]
          rfl
        _ = _ := old_event_preserved ρ ν hm f
    let r := eventMass ρ parity
    have hρ : Law (fun i => q i.succ) r ρ := by
      constructor
      · intro s
        exact Finset.sum_nonneg (fun b _ => h.nonneg (e.symm (s,b)))
      · change (∑ s, ∑ b, ν (s,b)) = 1
        rw [← Fintype.sum_prod_type]
        change (∑ z, μ (e.symm z)) = 1
        rw [e.symm.sum_comp]
        exact h.total
      · intro i
        calc
          _ = eventMass μ (fun s => s i.succ) := (hold (fun s => s i)).symm
          _ = q i.succ := h.marginal i.succ
      · rfl
    have hr := ih (fun i => q i.succ) (fun i => hq i.succ) r ρ hρ
    have hb := event_xor_bounds μ h.nonneg h.total
      (fun s => parity (fun i : Fin n => s i.succ)) (fun s => s 0)
    have hf : eventMass μ (fun s => parity (fun i : Fin n => s i.succ)) = r := hold parity
    have hg : eventMass μ (fun s => s 0) = q 0 := h.marginal 0
    have hx : eventMass μ
        (fun s => Bool.xor (parity (fun i : Fin n => s i.succ)) (s 0)) = t := h.odd
    rw [hf,hg,hx] at hb
    exact xor_step_bounds _ _ _ r t hr.1 hr.2 hb.1 hb.2

theorem attainable_iff (n : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t : ℝ) :
    (∃ μ : Bits n → ℝ, Law q t μ) ↔
      ((interval n q).1 ≤ t ∧ t ≤ (interval n q).2) := by
  constructor
  · rintro ⟨μ,hμ⟩
    exact law_in_interval n q hq t μ hμ
  · exact exists_law n q hq t

end
end CF.P01.RealParityRecursiveLaw
#print axioms CF.P01.RealParityRecursiveLaw.attainable_iff
