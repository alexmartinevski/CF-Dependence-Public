import CF.P01.RealParityExtension
import CF.P01.RealParityIntervalStep
import Mathlib.Data.Fin.Tuple.Basic

/-! Actual laws on Fin n → Bool attaining every point of the recursively
computed parity interval, including both endpoints and all degenerate means. -/
namespace CF.P01.RealParityRecursiveLaw
open CF.P01.RealParityTransport CF.P01.RealParityFiniteLift
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

def parity : {n : ℕ} → Bits n → Bool
  | 0, _ => false
  | n+1, s => Bool.xor (parity (fun i : Fin n => s i.succ)) (s 0)

def splitEquiv (n : ℕ) : Bits (n+1) ≃ Bits n × Bool where
  toFun s := (fun i => s i.succ, s 0)
  invFun z := Fin.cons z.2 z.1
  left_inv s := by funext i; induction i using Fin.cases <;> rfl
  right_inv z := by rcases z with ⟨s,b⟩; rfl

def interval : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0,0)
  | n+1, q =>
    let I := interval n (fun i => q i.succ)
    (xorLower I.1 I.2 (q 0), xorUpper I.1 I.2 (q 0))

structure Law {n : ℕ} (q : Fin n → ℝ) (t : ℝ) (μ : Bits n → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ μ s
  total : ∑ s, μ s = 1
  marginal : ∀ i, (∑ s, if s i = true then μ s else 0) = q i
  odd : (∑ s, if parity s = true then μ s else 0) = t

theorem interval_bounds (n : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    0 ≤ (interval n q).1 ∧ (interval n q).1 ≤ (interval n q).2 ∧
      (interval n q).2 ≤ 1 := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    have h := ih (fun i => q i.succ) (fun i => hq i.succ)
    exact xor_interval_bounds _ _ _ h.1 h.2.1 h.2.2 (hq 0).1 (hq 0).2

theorem old_event_preserved {S : Type*} [Fintype S]
    (μ : S → ℝ) (ν : S × Bool → ℝ) (hm : ∀ s, ∑ b, ν (s,b) = μ s)
    (f : S → Bool) :
    (∑ z : S × Bool, if f z.1 = true then ν z else 0) =
      ∑ s, if f s = true then μ s else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : f s = true
  · simpa only [h, ite_true] using hm s
  · simp [h]

theorem exists_law (n : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t : ℝ)
    (ht : (interval n q).1 ≤ t ∧ t ≤ (interval n q).2) :
    ∃ μ : Bits n → ℝ, Law q t μ := by
  induction n generalizing t with
  | zero =>
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    refine ⟨fun _ => 1, ?_⟩
    constructor
    · intro s; exact zero_le_one
    · simp
    · intro i; exact Fin.elim0 i
    · simp [parity]
  | succ n ih =>
    let q' : Fin n → ℝ := fun i => q i.succ
    have hq' : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 := fun i => hq i.succ
    have hb := interval_bounds n q' hq'
    obtain ⟨r,hrlo,hrhi,hrL,hrU⟩ := xor_step_witness
      (interval n q').1 (interval n q').2 (q 0) t
      hb.1 hb.2.1 hb.2.2 (hq 0).1 (hq 0).2 ht.1 ht.2
    obtain ⟨μ,hμ⟩ := ih q' hq' r ⟨hrlo,hrhi⟩
    have hrow : rowMass μ parity true = r := hμ.odd
    rw [← hrow] at hrL hrU
    obtain ⟨ν,hn,hs,hm,hq0,hpar⟩ := exists_xor_extension μ parity hμ.nonneg hμ.total
      (q 0) t hrL hrU
    let e := splitEquiv n
    refine ⟨fun s => ν (e s), ?_⟩
    constructor
    · intro s; exact hn (e s)
    · rw [e.sum_comp]; exact hs
    · intro i
      induction i using Fin.cases with
      | zero =>
        calc
          _ = ∑ z : Bits n × Bool, if z.2 = true then ν z else 0 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = q 0 := hq0
      | succ i =>
        calc
          _ = ∑ z : Bits n × Bool, if z.1 i = true then ν z else 0 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = ∑ s, if s i = true then μ s else 0 := old_event_preserved μ ν hm (fun s => s i)
          _ = q i.succ := hμ.marginal i
    · calc
        _ = ∑ z : Bits n × Bool, if Bool.xor (parity z.1) z.2 = true then ν z else 0 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = t := hpar

def lawPMF {n : ℕ} (q : Fin n → ℝ) (t : ℝ) (μ : Bits n → ℝ) (h : Law q t μ) :
    PMF (Bits n) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (μ s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => h.nonneg s), h.total]; simp)

theorem lawPMF_toReal {n : ℕ} (q : Fin n → ℝ) (t : ℝ) (μ : Bits n → ℝ)
    (h : Law q t μ) (s : Bits n) : (lawPMF q t μ h s).toReal = μ s :=
  ENNReal.toReal_ofReal (h.nonneg s)

theorem endpoints_attained (n : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    (∃ μ, Law q (interval n q).1 μ) ∧ (∃ μ, Law q (interval n q).2 μ) := by
  have h := interval_bounds n q hq
  exact ⟨exists_law n q hq _ ⟨le_rfl,h.2.1⟩, exists_law n q hq _ ⟨h.2.1,le_rfl⟩⟩

end
end CF.P01.RealParityRecursiveLaw
#print axioms CF.P01.RealParityRecursiveLaw.exists_law
#print axioms CF.P01.RealParityRecursiveLaw.endpoints_attained
