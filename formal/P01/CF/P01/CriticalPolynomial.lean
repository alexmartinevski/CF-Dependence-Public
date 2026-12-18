import CF.P01.ContinuousBranch
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# P01 A12: the exact critical polynomial

The finite odd binomial sum is obtained by taking the imaginary part of
`(1 + I*t)^d`.  De Moivre then identifies its value at `tan(theta)^2` with
the literal stationarity equation.  In particular the source angular
interval selects exactly the already constructed stationary branch.

All coefficients are integers; the real polynomial is their canonical image.
No enumeration, numerical root isolation or certificate is used.
-/

namespace CF.P01.CriticalPolynomial

open Finset Polynomial
open CF.P01.ContinuousBranch

/-- The integer polynomial appearing in the critical-point corollary. -/
noncomputable def integerPolynomial (d : ℕ) : Polynomial ℤ :=
  (∑ j ∈ range ((d - 1) / 2 + 1),
    C ((-1 : ℤ) ^ j * (d.choose (2 * j + 1) : ℤ)) * X ^ j) - 1

/-- The canonical real image of the integer critical polynomial. -/
noncomputable def criticalPolynomial (d : ℕ) : Polynomial ℝ :=
  (integerPolynomial d).map (Int.castRingHom ℝ)

/-- The odd binomial sum before subtraction of the stationary value one. -/
noncomputable def oddBinomialSum (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range ((d - 1) / 2 + 1),
    (-1 : ℝ) ^ j * (d.choose (2 * j + 1) : ℝ) * x ^ j

theorem criticalPolynomial_eval (d : ℕ) (x : ℝ) :
    (criticalPolynomial d).eval x = oddBinomialSum d x - 1 := by
  simp [criticalPolynomial, integerPolynomial, oddBinomialSum,
    Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- Its constant term is the natural nonzero value `d-1`. -/
theorem criticalPolynomial_eval_zero (d : ℕ) :
    (criticalPolynomial d).eval 0 = (d : ℝ) - 1 := by
  rw [criticalPolynomial_eval]
  simp [oddBinomialSum, Finset.sum_range_succ']

theorem criticalPolynomial_ne_zero {d : ℕ} (hd : 2 ≤ d) :
    criticalPolynomial d ≠ 0 := by
  intro hzero
  have heval := congrArg (fun p : Polynomial ℝ => p.eval 0) hzero
  rw [criticalPolynomial_eval_zero] at heval
  simp only [Polynomial.eval_zero] at heval
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- The even powers in the binomial expansion have zero imaginary part. -/
theorem even_binomial_term_im (d j : ℕ) (t : ℝ) :
    ((((t : ℂ) * Complex.I) ^ (2 * j)) *
      (d.choose (2 * j) : ℂ)).im = 0 := by
  have hI : Complex.I ^ (2 * j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq]
    simp
  rw [mul_pow, hI, ← Complex.ofReal_pow]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, zero_add, add_zero]

/-- The odd powers give exactly the signed natural binomial coefficients. -/
theorem odd_binomial_term_im (d j : ℕ) (t : ℝ) :
    ((((t : ℂ) * Complex.I) ^ (2 * j + 1)) *
      (d.choose (2 * j + 1) : ℂ)).im =
      t * ((-1 : ℝ) ^ j * (d.choose (2 * j + 1) : ℝ) * (t ^ 2) ^ j) := by
  have hI : Complex.I ^ (2 * j + 1) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) * Complex.I := by
    rw [pow_add, pow_mul, Complex.I_sq, pow_one]
    simp
  rw [mul_pow, hI]
  simp [← Complex.ofReal_pow, pow_add, pow_mul]
  ring

/-- Reindexing the odd binomial terms is a finite exact bijection. -/
theorem sum_odd_indices {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    (∑ k ∈ (range (d + 1)).filter (fun k => k % 2 = 1), f k) =
      ∑ j ∈ range ((d - 1) / 2 + 1), f (2 * j + 1) := by
  symm
  apply Finset.sum_bij (fun j _ => 2 * j + 1)
  · intro j hj
    have hj' : j < (d - 1) / 2 + 1 := Finset.mem_range.mp hj
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor <;> omega
  · intro i hi j hj hij
    omega
  · intro k hk
    have hk' : k < d + 1 ∧ k % 2 = 1 := by
      simpa only [Finset.mem_filter, Finset.mem_range] using hk
    refine ⟨k / 2, ?_, ?_⟩
    · apply Finset.mem_range.mpr
      omega
    · omega
  · intro j hj
    rfl

/-- The imaginary part of the binomial theorem gives the complete odd sum. -/
theorem im_one_add_mul_I_pow {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    ((1 + (t : ℂ) * Complex.I) ^ d).im =
      t * oddBinomialSum d (t ^ 2) := by
  have hbinomial : (1 + (t : ℂ) * Complex.I) ^ d =
      ∑ k ∈ range (d + 1),
        ((t : ℂ) * Complex.I) ^ k * (d.choose k : ℂ) := by
    rw [show (1 : ℂ) + (t : ℂ) * Complex.I = (t : ℂ) * Complex.I + 1 by ring,
      add_pow]
    simp
  let f : ℕ → ℝ := fun k =>
    (((t : ℂ) * Complex.I) ^ k * (d.choose k : ℂ)).im
  have hfilter : (∑ k ∈ range (d + 1), f k) =
      ∑ k ∈ (range (d + 1)).filter (fun k => k % 2 = 1), f k := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    have heven : k % 2 = 0 := by
      have hodd : ¬ k % 2 = 1 := by
        intro ho
        exact hnot (Finset.mem_filter.mpr ⟨hk, ho⟩)
      omega
    have hk' : k = 2 * (k / 2) := by omega
    dsimp [f]
    rw [hk']
    exact even_binomial_term_im d (k / 2) t
  calc
    ((1 + (t : ℂ) * Complex.I) ^ d).im =
        ∑ k ∈ range (d + 1), f k := by
          rw [hbinomial, Complex.im_sum]
    _ = ∑ k ∈ (range (d + 1)).filter (fun k => k % 2 = 1), f k := hfilter
    _ = ∑ j ∈ range ((d - 1) / 2 + 1), f (2 * j + 1) := sum_odd_indices hd f
    _ = ∑ j ∈ range ((d - 1) / 2 + 1),
        t * ((-1 : ℝ) ^ j * (d.choose (2 * j + 1) : ℝ) * (t ^ 2) ^ j) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact odd_binomial_term_im d j t
    _ = t * oddBinomialSum d (t ^ 2) := by
          simp only [oddBinomialSum, Finset.mul_sum]

/-- De Moivre proved by the exact addition laws. -/
theorem cos_sin_pow (d : ℕ) (θ : ℝ) :
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ d =
      (Real.cos ((d : ℝ) * θ) : ℂ) +
        (Real.sin ((d : ℝ) * θ) : ℂ) * Complex.I := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih]
    have harg : ((d + 1 : ℕ) : ℝ) * θ = (d : ℝ) * θ + θ := by
      push_cast
      ring
    rw [harg, Real.cos_add, Real.sin_add]
    apply Complex.ext <;> simp <;> ring

/-- Exact trigonometric interpretation of the odd binomial polynomial. -/
theorem sin_nat_mul_eq_oddBinomialSum {d : ℕ} (hd : 1 ≤ d) (θ : ℝ)
    (hc : Real.cos θ ≠ 0) :
    Real.sin ((d : ℝ) * θ) =
      Real.sin θ * Real.cos θ ^ (d - 1) *
        oddBinomialSum d (Real.tan θ ^ 2) := by
  have hfactor : (Real.cos θ : ℂ) *
      (1 + (Real.tan θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.add_re, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.I_re, Complex.I_im]
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc]
  have hpow := congrArg Complex.im (congrArg (fun z : ℂ => z ^ d) hfactor)
  rw [mul_pow, cos_sin_pow] at hpow
  rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, im_one_add_mul_I_pow hd] at hpow
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add] at hpow
  have hdegree : Real.cos θ ^ d = Real.cos θ ^ (d - 1) * Real.cos θ := by
    rw [← pow_succ]
    congr 1
    omega
  have htan : Real.cos θ ^ d * Real.tan θ =
      Real.sin θ * Real.cos θ ^ (d - 1) := by
    rw [hdegree, Real.tan_eq_sin_div_cos]
    field_simp [hc]
    <;> ring
  calc
    Real.sin ((d : ℝ) * θ) = Real.cos θ ^ d *
        (Real.tan θ * oddBinomialSum d (Real.tan θ ^ 2)) := hpow.symm
    _ = (Real.cos θ ^ d * Real.tan θ) *
        oddBinomialSum d (Real.tan θ ^ 2) := by ring
    _ = _ := by rw [htan]

/-- A polynomial root is equivalent to the full stationary equation. -/
theorem criticalPolynomial_tan_sq_eq_zero_iff {d : ℕ} (hd : 1 ≤ d)
    (θ : ℝ) (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0) :
    (criticalPolynomial d).eval (Real.tan θ ^ 2) = 0 ↔
      Real.sin ((d : ℝ) * θ) = Real.sin θ * Real.cos θ ^ (d - 1) := by
  rw [criticalPolynomial_eval, sub_eq_zero,
    sin_nat_mul_eq_oddBinomialSum hd θ hc]
  have hden : Real.sin θ * Real.cos θ ^ (d - 1) ≠ 0 :=
    mul_ne_zero hs (pow_ne_zero _ hc)
  constructor
  · intro h
    rw [h, mul_one]
  · intro h
    apply mul_left_cancel₀ hden
    simpa only [mul_one] using h

/-- The square tangent of the accepted scalar optimizer is a root. -/
theorem criticalPolynomial_angle_eq_zero {d : ℕ} (hd : 3 ≤ d) :
    (criticalPolynomial d).eval (Real.tan (angle (d : ℝ)) ^ 2) = 0 := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  apply (criticalPolynomial_tan_sq_eq_zero_iff (d := d) (by omega)
    (angle (d : ℝ)) (sin_pos_on_interior hp (angle_spec hp).1).ne'
    (cos_pos_on_domain hp ⟨(angle_spec hp).1.1.le, (angle_spec hp).1.2.le⟩).ne').2
  exact (stability_scalar_inputs hd).2.2.2.1

theorem criticalPolynomial_isRoot {d : ℕ} (hd : 3 ≤ d) :
    (criticalPolynomial d).IsRoot (Real.tan (angle (d : ℝ)) ^ 2) :=
  criticalPolynomial_angle_eq_zero hd

/-- The source localization selects exactly the accepted optimizer. -/
theorem localized_root_iff_angle {d : ℕ} (hd : 3 ≤ d) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / ((d : ℝ) + 1)) (Real.pi / (d : ℝ))) :
    (criticalPolynomial d).eval (Real.tan θ ^ 2) = 0 ↔ θ = angle (d : ℝ) := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hθi : θ ∈ Set.Ioo 0 (Real.pi / (d : ℝ)) :=
    ⟨lt_trans (lower_pos hp) hθ.1, hθ.2⟩
  constructor
  · intro hroot
    have hstat := (criticalPolynomial_tan_sq_eq_zero_iff (d := d) (by omega) θ
      (sin_pos_on_interior hp hθi).ne'
      (cos_pos_on_domain hp ⟨hθi.1.le, hθi.2.le⟩).ne').1 hroot
    apply eq_angle_of_stationary hp hθi
    have hexp : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    simp only [equation, denominator, hexp, Real.rpow_natCast, sub_eq_zero]
    exact hstat
  · rintro rfl
    exact criticalPolynomial_angle_eq_zero hd

/-- Existence and uniqueness of the root selected by the exact source interval. -/
theorem exists_unique_localized_root {d : ℕ} (hd : 3 ≤ d) :
    ∃! θ : ℝ,
      θ ∈ Set.Ioo (Real.pi / ((d : ℝ) + 1)) (Real.pi / (d : ℝ)) ∧
      (criticalPolynomial d).eval (Real.tan θ ^ 2) = 0 := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  refine ⟨angle (d : ℝ), ⟨angle_localized hp, criticalPolynomial_angle_eq_zero hd⟩, ?_⟩
  intro θ hθ
  exact (localized_root_iff_angle hd hθ.1).1 hθ.2

/-- Uniqueness stated for the polynomial variable itself: the source interval
selects exactly one root through the square-tangent substitution. -/
theorem exists_unique_selected_polynomial_root {d : ℕ} (hd : 3 ≤ d) :
    ∃! x : ℝ,
      (∃ θ ∈ Set.Ioo (Real.pi / ((d : ℝ) + 1)) (Real.pi / (d : ℝ)),
        x = Real.tan θ ^ 2) ∧ (criticalPolynomial d).eval x = 0 := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  refine ⟨Real.tan (angle (d : ℝ)) ^ 2,
    ⟨⟨angle (d : ℝ), angle_localized hp, rfl⟩, criticalPolynomial_angle_eq_zero hd⟩, ?_⟩
  rintro x ⟨⟨θ, hθ, hx⟩, hroot⟩
  have hθeq : θ = angle (d : ℝ) :=
    (localized_root_iff_angle hd hθ).1 (by simpa only [hx] using hroot)
  simpa only [hθeq] using hx

end CF.P01.CriticalPolynomial

#print axioms CF.P01.CriticalPolynomial.im_one_add_mul_I_pow
#print axioms CF.P01.CriticalPolynomial.criticalPolynomial_angle_eq_zero
#print axioms CF.P01.CriticalPolynomial.exists_unique_localized_root
#print axioms CF.P01.CriticalPolynomial.exists_unique_selected_polynomial_root
