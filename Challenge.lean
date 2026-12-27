module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! # Arithmetic and stability of Fourier dependence maxima

For a law on the integers from 0 to M, the polynomial Fp is its probability
generating polynomial and H is the one-variable variance profile used in the
Gaussian scale-mixture paper. D is its supremum on the unit interval. The
first statement constructs an arithmetic family with prescribed odd degree;
the second concerns derivatives in rational zero-sum directions; the third
states the exact total-variation modulus on the full simplex. The probabilistic
reduction, the other derivative assertions and dense-class nonattainment
are not asserted by these three selected declarations.
-/

open Finset Polynomial IntermediateField
open scoped BigOperators

namespace P33Contract

/-- Exponent of the final power-of-two weight, chosen from the parity of M and the 2-adic valuation of M+1. -/
def e (M : ℕ) : ℕ := if Odd M then padicValNat 2 (M + 1) else 2

/-- Final base weight, the power of two 2^e. -/
def T (M : ℕ) : ℕ := 2 ^ e M

/-- Largest odd index r with r+1 strictly below M, for M at least three. -/
def r (M : ℕ) : ℕ := if Odd M then M - 2 else M - 3

/-- Length of the terminal residue pattern modulo three. -/
def d (M : ℕ) : ℕ := if M % 3 = 2 then 1 else if M % 3 = 0 ∧ Even M then 2 else 3

/-- Starting index of that terminal residue pattern. -/
def a (M : ℕ) : ℕ := M - d M

/-- The four parity and residue cases for the modulo-three pattern. -/
def row (M i : ℕ) : ℕ :=
  if M % 3 = 2 then 1
  else if M % 3 = 0 ∧ Even M then (if i = 1 then 0 else 1)
  else if M % 3 = 1 then (if i = 2 then 2 else 1)
  else (if i = 1 then 2 else 1)

/-- Required residue modulo three at index j. -/
def res3 (M j : ℕ) : ℕ := if j < a M then 0 else T M * row M (j - a M) % 3

/-- Pair consisting of the modulus (two or four) and required residue at j. -/
def res2 (M j : ℕ) : ℕ × ℕ :=
  if j = r M then (2, 1) else if j = r M + 1 then (4, 2) else if Even j then (4, 0) else (2, 0)

/-- Least positive integer at most twelve satisfying the specified congruences, or zero when absent. -/
def least (q t ρ : ℕ) : ℕ :=
  ((List.range 13).find? fun n => 0 < n && n % q == t && n % 3 == ρ).getD 0

/-- Base positive integer weight at index j in the congruence construction. -/
def b (M j : ℕ) : ℕ :=
  if j = 0 then (if M = 3 then 4 else 12)
  else if j = M then T M
  else least (res2 M j).1 (res2 M j).2 (res3 M j)

/-- Common congruence step used to perturb the integer weights. -/
def Lstep (M : ℕ) : ℕ := 9 * max 8 (2 * T M)

/-- Total of the base weights from zero through M. -/
def Sb (M : ℕ) : ℕ := ∑ j ∈ range (M + 1), b M j

/-- Normalize an integer weight vector by its sum on the indices 0 through M. -/
noncomputable def pw (w : ℕ → ℕ) (M : ℕ) (j : ℕ) : ℝ := (w j : ℝ) / ((∑ i ∈ range (M + 1), w i : ℕ) : ℝ)

/-- Infimum of positive common denominators on the finite support; the relevant laws in the theorem are rational. -/
noncomputable def denom (M : ℕ) (p : ℕ → ℝ) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∀ j ≤ M, ∃ c : ℤ, (h : ℝ) * p j = c}

/-- Nonnegative probability weights summing to one on the finite index set 0 through M. -/
structure Law (M : ℕ) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ j ≤ M, 0 ≤ p j
  sum : ∑ j ∈ range (M + 1), p j = 1

/-- Finite weighted sum of a function f on 0 through M. -/
def E (M : ℕ) (p f : ℕ → ℝ) : ℝ := ∑ j ∈ range (M + 1), p j * f j

/-- Probability generating polynomial evaluated at u. -/
def Fp (M : ℕ) (p : ℕ → ℝ) (u : ℝ) : ℝ := E M p fun j => u ^ j

/-- Variance profile u squared times the difference between Fp evaluated at u squared and the square of Fp at u. -/
def H (M : ℕ) (p : ℕ → ℝ) (u : ℝ) : ℝ := u ^ 2 * (Fp M p (u ^ 2) - Fp M p u ^ 2)

/-- Supremum of the variance profile over the real unit interval. -/
noncomputable def D (M : ℕ) (p : ℕ → ℝ) : ℝ := sSup (H M p '' Set.Icc 0 1)

/-- Law with positive rational weights, unique maximizer, equality of value and frequency fields, degree 2M−1 and full symmetric normal-closure Galois group. -/
structure Good (M : ℕ) (p : ℕ → ℝ) : Prop where
  law : Law M p
  pos : ∀ j ≤ M, 0 < p j
  rational : ∀ j ≤ M, ∃ q : ℚ, p j = q
  unique : ∃! u : ℝ, u ∈ Set.Icc 0 1 ∧ H M p u = D M p
  fields : ∀ u : ℝ, u ∈ Set.Icc 0 1 → H M p u = D M p → (0 < u ∧ u < 1) ∧ ℚ⟮D M p⟯ = ℚ⟮u⟯
  degree : Module.finrank ℚ ℚ⟮D M p⟯ = 2 * M - 1
  galois : ∀ (L : Type) [Field L] [Algebra ℚ L] [IsNormalClosure ℚ ℚ⟮D M p⟯ L],
    Nonempty (Gal(L/ℚ) ≃* Equiv.Perm (Fin (2 * M - 1)))

/-- Infimum of common denominators over all laws satisfying Good. -/
noncomputable def Hmin (M : ℕ) : ℕ := sInf (denom M '' {p | Good M p})

/-- Law obtained by normalizing the prescribed base vector plus a nonnegative integer multiple of the common step at each index. -/
def InClass (M : ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℕ, p = pw (fun j => b M j + Lstep M * z j) M

/-- Directional derivative of D under the indicated real perturbation of p. -/
noncomputable def dD (M : ℕ) (p d : ℕ → ℝ) : ℝ := deriv (fun h : ℝ => D M fun j => p j + h * d j) 0

/-- Total variation distance between finite laws, half the sum of absolute coordinate differences. -/
noncomputable def TV (M : ℕ) (p q : ℕ → ℝ) : ℝ := (∑ j ∈ range (M + 1), |p j - q j|) / 2

/-- Sharp radius factor t(1−t), where t is the minimum of the radius and one half. -/
noncomputable def beta (ε : ℝ) : ℝ := min ε (1 / 2) * (1 - min ε (1 / 2))

/-- Sharp dimension-dependent factor M²/(M+1)^(2+2/M). -/
noncomputable def CM (M : ℕ) : ℝ := (M : ℝ) ^ 2 / ((M : ℝ) + 1) ^ (2 + 2 / (M : ℝ))

end P33Contract

namespace P33Palomar

open P33Contract Finset IntermediateField

variable {M : ℕ} {p : ℕ → ℝ}

/-- Arithmetic part of Theorem 1.1: constructed good laws, global denominator bounds, the exact constructed-family minimum and its equality cases. -/
theorem prescribed_degree (hM : 3 ≤ M) :
    (∀ z : ℕ → ℕ, Good M (pw (fun j => b M j + Lstep M * z j) M)) ∧
    M + 1 ≤ Hmin M ∧ Hmin M ≤ Sb M ∧
    IsLeast (Set.range fun z : ℕ → ℕ => denom M (pw (fun j => b M j + Lstep M * z j) M)) (Sb M) ∧
    (∀ z : ℕ → ℕ, denom M (pw (fun j => b M j + Lstep M * z j) M) = Sb M ↔
      ∀ j ≤ M, pw (fun j => b M j + Lstep M * z j) M j = pw (b M) M j) ∧
    Sb M ≤ 10 * M - 3 ∧
    (Sb M = 10 * M - 3 ↔ ∃ j, 1 ≤ j ∧ M = 2 ^ (2 * j + 1) - 1) := by
  sorry

/-- Field-generation assertion of Theorem 1.2 for each nonzero rational zero-sum redistribution. -/
theorem derivative_generates (hM : 3 ≤ M) (hp : InClass M p) {d : ℕ → ℚ}
    (hd : ∃ j ≤ M, d j ≠ 0) (hs : ∑ j ∈ range (M + 1), d j = 0) :
    ℚ⟮dD M p fun j => (d j : ℝ)⟯ = ℚ⟮D M p⟯ := by
  sorry

/-- Full-simplex assertion of Theorem 1.3: the exact greatest attainable change at a nonnegative radius. -/
theorem modulus_simplex (hM : 1 ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p q, Law M p ∧ Law M q ∧ TV M p q ≤ ε ∧ x = |D M p - D M q|}
      (CM M * beta ε) := by
  sorry

end P33Palomar
