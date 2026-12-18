import CF.P01.SaturationVectorSplit

/-!
# FORM P01 R63: finite convex mixing of saturated phase witnesses

A saturated extremizer can be encoded as a finite probability mixture
of deterministic unit-circle phase vectors with product constantly -1.
The encoding is exact real/complex algebra, not a numerical finite
search. This module shows closure of that class under every convex
mixture, allowing the recursive geometric splitting of R62 to
be translated into a probability coupling.

The conversion of such a weighted finite law to a Bochner integral
is a separate proof step.
-/

namespace CF.P01

/-- A finite atomic probability coupling with marginal means r,
    unit-modulus coordinates and constant product -1. -/
structure SaturatedFiniteWitness {d : ℕ} (r : Fin d → ℝ) where
  n : ℕ
  weight : Fin n → ℝ
  atom : Fin n → Fin d → ℂ
  weight_nonneg : ∀ k, 0 ≤ weight k
  weight_sum : (∑ k : Fin n, weight k) = 1
  unit_norm : ∀ k i, ‖atom k i‖ = 1
  product_neg_one : ∀ k, (∏ i : Fin d, atom k i) = (-1 : ℂ)
  marginal : ∀ i, (∑ k : Fin n, (weight k : ℂ) * atom k i) = (r i : ℂ)

/-- Every convex combination of two saturated finite laws again
    has a saturated finite law. The atoms are appended and their
    weights multiplied by the natural convex coefficients. -/
noncomputable def SaturatedFiniteWitness.mix
    {d : ℕ} {r s : Fin d → ℝ}
    (A : SaturatedFiniteWitness r)
    (B : SaturatedFiniteWitness s)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    SaturatedFiniteWitness (fun i => w * r i + (1 - w) * s i) := by
  let p : Fin (A.n + B.n) → ℝ :=
    Fin.append (fun k => w * A.weight k)
      (fun k => (1 - w) * B.weight k)
  let z : Fin (A.n + B.n) → Fin d → ℂ :=
    Fin.append A.atom B.atom
  refine {
    n := A.n + B.n,
    weight := p,
    atom := z,
    weight_nonneg := ?_,
    weight_sum := ?_,
    unit_norm := ?_,
    product_neg_one := ?_,
    marginal := ?_
  }
  · intro k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · change 0 ≤ p (Fin.castAdd B.n a)
      simp only [p, Fin.append_left]
      exact mul_nonneg hw0 (A.weight_nonneg a)
    · change 0 ≤ p (Fin.natAdd A.n b)
      simp only [p, Fin.append_right]
      exact mul_nonneg (sub_nonneg.mpr hw1) (B.weight_nonneg b)
  · change (∑ k : Fin (A.n + B.n), p k) = 1
    simp only [Fin.sum_univ_add, p, Fin.append_left,
      Fin.append_right, ← Finset.mul_sum]
    rw [A.weight_sum, B.weight_sum]
    ring
  · intro k i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · change ‖z (Fin.castAdd B.n a) i‖ = 1
      simpa only [z, Fin.append_left] using A.unit_norm a i
    · change ‖z (Fin.natAdd A.n b) i‖ = 1
      simpa only [z, Fin.append_right] using B.unit_norm b i
  · intro k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · change (∏ i : Fin d, z (Fin.castAdd B.n a) i) = -1
      simpa only [z, Fin.append_left] using A.product_neg_one a
    · change (∏ i : Fin d, z (Fin.natAdd A.n b) i) = -1
      simpa only [z, Fin.append_right] using B.product_neg_one b
  · intro i
    change (∑ k : Fin (A.n + B.n),
      (p k : ℂ) * z k i) =
        ((w * r i + (1 - w) * s i : ℝ) : ℂ)
    rw [Fin.sum_univ_add]
    simp only [p, z, Fin.append_left, Fin.append_right]
    have hA :
        (∑ k : Fin A.n, ((w * A.weight k : ℝ) : ℂ) * A.atom k i) =
          (w : ℂ) * (r i : ℂ) := by
      calc
        (∑ k : Fin A.n, ((w * A.weight k : ℝ) : ℂ) * A.atom k i) =
            (w : ℂ) *
              (∑ k : Fin A.n, (A.weight k : ℂ) * A.atom k i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          push_cast
          ring
        _ = (w : ℂ) * (r i : ℂ) := by rw [A.marginal i]
    have hB :
        (∑ k : Fin B.n,
            (((1 - w) * B.weight k : ℝ) : ℂ) * B.atom k i) =
          ((1 - w : ℝ) : ℂ) * (s i : ℂ) := by
      calc
        (∑ k : Fin B.n,
            (((1 - w) * B.weight k : ℝ) : ℂ) * B.atom k i) =
            ((1 - w : ℝ) : ℂ) *
              (∑ k : Fin B.n, (B.weight k : ℂ) * B.atom k i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          push_cast
          ring
        _ = ((1 - w : ℝ) : ℂ) * (s i : ℂ) := by
          rw [B.marginal i]
    rw [hA, hB]
    push_cast
    ring

end CF.P01

#print axioms CF.P01.SaturatedFiniteWitness.mix
