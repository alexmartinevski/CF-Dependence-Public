import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Eight lemmas on product moments, inverse recovery and stability. See README.md for the scope of each. -/
namespace CF.ProductMoments

/-- P01. The positive centre excludes the coincident-circles case. -/
theorem P01_re {z : ℂ} {c : ℝ} (hc : 0 < c) (hu : ‖z‖ = 1)
    (hd : ‖z - c‖ ^ 2 = 1 - c ^ 2) : z.re = c := by
  have hz := Complex.sq_norm_sub_sq_im z
  have hz' := Complex.sq_norm_sub_sq_im (z - c)
  rw [hu] at hz
  simp only [hd, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re, Complex.ofReal_re] at hz'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show c * (z.re - c) = 0 by linarith)).resolve_left hc.ne'

/-- P01. Common factor after independence has been used on each moment. -/
theorem P01_modulus {ι : Type*} (s : Finset ι) (z : ι → ℂ) (a b : ℂ) :
    a * (∏ j ∈ s, z j) - b * (∏ j ∈ s, z j) = (a-b) * (∏ j ∈ s, z j) ∧
    ‖a * (∏ j ∈ s, z j) - b * (∏ j ∈ s, z j)‖ = ‖a-b‖ * (∏ j ∈ s, ‖z j‖) := by
  rw [← sub_mul, norm_mul, Complex.norm_prod]
  exact ⟨rfl, rfl⟩

/-- P53. The centre and radius determine two symmetric functions of the squared moduli. -/
theorem P53_invariants {x y R L : ℝ} (hr : R = x*y)
    (hl : L^2 = (1-x^2)*(1-y^2)) :
    x^2+y^2 = 1+R^2-L^2 ∧ x^2*y^2 = R^2 := by
  rw [hr,hl]
  constructor <;> ring

/-- P53. Unordered uniqueness for two nonnegative moduli. -/
theorem P53_unique {x y u v R L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : R = x*y) (ht : R = u*v)
    (hl : L^2 = (1-x^2)*(1-y^2)) (hk : L^2 = (1-u^2)*(1-v^2)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have h₁ := (P53_invariants hr hl).1
  have h₂ := (P53_invariants ht hk).1
  have h : x+y = u+v := (sq_eq_sq₀ (add_nonneg hx hy) (add_nonneg hu hv)).mp
    (by linarith)
  have he : (x-u)*(x-v) = 0 := by
    have hm : x*(x+y) = x*(u+v) := congrArg (fun t => x*t) h
    linarith
  rcases mul_eq_zero.mp he with h'|h'
  · exact Or.inl ⟨sub_eq_zero.mp h', by linarith⟩
  · exact Or.inr ⟨sub_eq_zero.mp h', by linarith⟩

/-- P13. The continuations of the leading terms differ by a square, u = π/d. -/
theorem P13_branches (t u : ℝ) :
    2*t^2+2*u^2 - 4*u*t = 2*(t-u)^2 := by ring

/-- P13. Pointwise inequality to integrate over Y > 2b, b = rt. -/
theorem P13_tail {Y D b e : ℝ} (hb : 0 ≤ b) (hy : 2*b < Y)
    (h : Y ≤ D + e) : Y^2 ≤ 8*((D-b)^2 + e^2) := by
  have hu : Y ≤ 2*((D-b)+e) := by linarith
  have hs : Y^2 ≤ (2*((D-b)+e))^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr hu
  linarith [sq_nonneg ((D-b)-e)]

/-- P13. Exact conditional gap, without excluding p=0 or p=1. -/
theorem P13_gap (p x y : ℝ) :
    p*x^2 + (1-p)*y^2 - p*(1-p)*(x+y)^2 = (p*x-(1-p)*y)^2 := by ring

/-- P13. Scalar bound conditional on the distance sum inequality, u = A-rt. -/
theorem P13_balance {p x y u : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hu : 0 ≤ u)
    (h : 2*u ≤ x+y) : 4*p*(1-p)*u^2 ≤ p*x^2 + (1-p)*y^2 := by
  have hs : (2*u)^2 ≤ (x+y)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr h
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hp (sub_nonneg.mpr hq))
  linarith [P13_gap p x y, sq_nonneg (p*x-(1-p)*y)]
end CF.ProductMoments
#print axioms CF.ProductMoments.P01_re
#print axioms CF.ProductMoments.P01_modulus
#print axioms CF.ProductMoments.P53_invariants
#print axioms CF.ProductMoments.P53_unique
#print axioms CF.ProductMoments.P13_branches
#print axioms CF.ProductMoments.P13_tail
#print axioms CF.ProductMoments.P13_gap
#print axioms CF.ProductMoments.P13_balance
