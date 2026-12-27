module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Order.Compact


@[expose] public section

/-! # P33 · Proposition 2.1: reduction over all frequencies

The bivariate law is the normal variance mixture of the paper. Its Fourier defect is a covariance;
Lagrange's identity gives both the reduction to equal frequencies and the equality case. -/

namespace CF.P33

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Laws and profiles -/

/-- A probability vector on `{0, …, M}`. -/
structure Law (M : ℕ) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ j ≤ M, 0 ≤ p j
  sum : ∑ j ∈ range (M + 1), p j = 1

/-- The expectation of `f` under `p`. -/
def E (M : ℕ) (p f : ℕ → ℝ) : ℝ := ∑ j ∈ range (M + 1), p j * f j

/-- The generating function `F`. -/
def Fp (M : ℕ) (p : ℕ → ℝ) (u : ℝ) : ℝ := E M p fun j => u ^ j

/-- The profile `H_p(u) = u² (F(u²) - F(u)²)`. -/
def H (M : ℕ) (p : ℕ → ℝ) (u : ℝ) : ℝ := u ^ 2 * (Fp M p (u ^ 2) - Fp M p u ^ 2)

/-- The maximum of the profile on the unit interval. -/
noncomputable def D (M : ℕ) (p : ℕ → ℝ) : ℝ := sSup (H M p '' Set.Icc 0 1)

/-- The mixing variable is not constant. -/
def Nonconst (M : ℕ) (p : ℕ → ℝ) : Prop := ∃ i j, i < j ∧ j ≤ M ∧ 0 < p i ∧ 0 < p j

/-- Lagrange's identity in polarized form. -/
theorem pair_formula₂ (w a b : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, ∑ i ∈ range j, w i * w j * ((a i - a j) * (b i - b j)) =
      (∑ j ∈ range n, w j) * (∑ j ∈ range n, w j * (a j * b j)) -
        (∑ j ∈ range n, w j * a j) * (∑ j ∈ range n, w j * b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    have : ∑ i ∈ range n, w i * w n * ((a i - a n) * (b i - b n)) =
        w n * ((∑ i ∈ range n, w i * (a i * b i)) - a n * (∑ i ∈ range n, w i * b i) -
          b n * (∑ i ∈ range n, w i * a i) + a n * b n * ∑ i ∈ range n, w i) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this]; ring

theorem pair_sum_nonneg {n : ℕ} {f : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j < n → 0 ≤ f i j) :
    0 ≤ ∑ j ∈ range n, ∑ i ∈ range j, f i j :=
  sum_nonneg fun j hj => sum_nonneg fun i hi => h i j (mem_range.1 hi) (mem_range.1 hj)

theorem pair_sum_pos {n : ℕ} {f : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j < n → 0 ≤ f i j)
    {i j : ℕ} (hij : i < j) (hj : j < n) (hf : 0 < f i j) :
    0 < ∑ j ∈ range n, ∑ i ∈ range j, f i j :=
  sum_pos' (fun j hj => sum_nonneg fun i hi => h i j (mem_range.1 hi) (mem_range.1 hj))
    ⟨j, mem_range.2 hj, sum_pos' (fun i hi => h i j (mem_range.1 hi) hj) ⟨i, mem_range.2 hij, hf⟩⟩

variable {M : ℕ} {p : ℕ → ℝ}

/-- The covariance of `a ^ W` and `b ^ W`. -/
def cov (M : ℕ) (p : ℕ → ℝ) (a b : ℝ) : ℝ :=
  E M p (fun j => a ^ (j + 1) * b ^ (j + 1)) - E M p (fun j => a ^ (j + 1)) * E M p fun j => b ^ (j + 1)

theorem cov_eq_pairs (hp : Law M p) (a b : ℝ) : cov M p a b = ∑ j ∈ range (M + 1), ∑ i ∈ range j,
    p i * p j * ((a ^ (i + 1) - a ^ (j + 1)) * (b ^ (i + 1) - b ^ (j + 1))) := by
  rw [pair_formula₂ p (fun j => a ^ (j + 1)) (fun j => b ^ (j + 1)), hp.sum, one_mul]; rfl

theorem H_eq_cov (u : ℝ) : H M p u = cov M p u u := by
  have h1 : E M p (fun j => u ^ (j + 1) * u ^ (j + 1)) = u ^ 2 * Fp M p (u ^ 2) := by
    rw [Fp, E, E, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h2 : E M p (fun j => u ^ (j + 1)) = u * Fp M p u := by
    rw [Fp, E, E, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [cov, h1, h2, H]; ring

theorem H_nonneg (hp : Law M p) (u : ℝ) : 0 ≤ H M p u := by
  rw [H_eq_cov, cov_eq_pairs hp]
  exact pair_sum_nonneg fun i j hij hj => mul_nonneg
    (mul_nonneg (hp.nonneg i (by omega)) (hp.nonneg j (by omega))) (mul_self_nonneg _)

theorem H_pos (hp : Law M p) (hn : Nonconst M p) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    0 < H M p u := by
  obtain ⟨i, j, hij, hj, hpi, hpj⟩ := hn
  rw [H_eq_cov, cov_eq_pairs hp]
  refine pair_sum_pos (fun i j hij hj => mul_nonneg
    (mul_nonneg (hp.nonneg i (by omega)) (hp.nonneg j (by omega))) (mul_self_nonneg _)) hij
    (by omega : j < M + 1) (mul_pos (mul_pos hpi hpj) (mul_self_pos.2 (sub_ne_zero.2 ?_)))
  exact (pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)).ne'

theorem H_zero : H M p 0 = 0 := by simp [H]

theorem H_one (hp : Law M p) : H M p 1 = 0 := by simp [H, Fp, E, hp.sum]

theorem continuous_H (M : ℕ) (p : ℕ → ℝ) : Continuous (H M p) := by
  unfold H Fp E; fun_prop

theorem H_le_D {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : H M p u ≤ D M p :=
  le_csSup (isCompact_Icc.image (continuous_H M p)).bddAbove ⟨u, ⟨h0, h1⟩, rfl⟩

theorem exists_max (M : ℕ) (p : ℕ → ℝ) : ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ H M p u = D M p := by
  obtain ⟨u, ⟨h0, h1⟩, hu⟩ := (isCompact_Icc.image (continuous_H M p)).sSup_mem
    (Set.Nonempty.image _ (Set.nonempty_Icc.2 zero_le_one))
  exact ⟨u, h0, h1, hu⟩

theorem D_le {c : ℝ} (h : ∀ u, 0 ≤ u → u ≤ 1 → H M p u ≤ c) : D M p ≤ c := by
  obtain ⟨u, h0, h1, hu⟩ := exists_max M p
  exact hu ▸ h u h0 h1

theorem D_nonneg (M : ℕ) (p : ℕ → ℝ) : 0 ≤ D M p := by
  have := H_le_D (M := M) (p := p) le_rfl zero_le_one
  rwa [H_zero] at this

theorem D_pos (hp : Law M p) (hn : Nonconst M p) : 0 < D M p :=
  (H_pos hp hn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).trans_le
    (H_le_D (by norm_num) (by norm_num))

/-- Every maximizer of a nonconstant profile is interior. -/
theorem max_interior (hp : Law M p) (hn : Nonconst M p) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (hu : H M p u = D M p) : 0 < u ∧ u < 1 := by
  have hD := D_pos hp hn
  refine ⟨h0.lt_of_ne' fun h => ?_, h1.lt_of_ne fun h => ?_⟩
  · rw [h, H_zero] at hu; exact hD.ne hu
  · rw [h, H_one hp] at hu; exact hD.ne hu

/-! ### The covariance bound -/

theorem cov_nonneg (hp : Law M p) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) : 0 ≤ cov M p a b := by
  rw [cov_eq_pairs hp]
  exact pair_sum_nonneg fun i j hij hj => mul_nonneg
    (mul_nonneg (hp.nonneg i (by omega)) (hp.nonneg j (by omega)))
    (mul_nonneg (sub_nonneg.2 (pow_le_pow_of_le_one ha ha1 (by omega)))
      (sub_nonneg.2 (pow_le_pow_of_le_one hb hb1 (by omega))))

/-- The gap in the Cauchy–Schwarz step, for frequencies `a = x²`, `b = y²`. -/
theorem H_sub_cov (x y : ℝ) (hx : 0 < x) : H M p (x * y) - cov M p (x ^ 2) (y ^ 2) =
    ∑ j ∈ range (M + 1), ∑ i ∈ range j, p i * (x ^ 2) ^ (i + 1) * (p j * (x ^ 2) ^ (j + 1)) *
      (((y / x) ^ (i + 1) - (y / x) ^ (j + 1)) * ((y / x) ^ (i + 1) - (y / x) ^ (j + 1))) := by
  rw [pair_formula₂ (fun j => p j * (x ^ 2) ^ (j + 1)) (fun j => (y / x) ^ (j + 1))
    (fun j => (y / x) ^ (j + 1)), H_eq_cov, cov, cov]
  have h1 : ∀ j, p j * (x ^ 2) ^ (j + 1) * ((y / x) ^ (j + 1) * (y / x) ^ (j + 1)) =
      p j * (y ^ 2) ^ (j + 1) := fun j => by
    rw [mul_assoc, ← mul_pow, ← mul_pow]; congr 2; field_simp
  have h2 : ∀ j, p j * (x ^ 2) ^ (j + 1) * (y / x) ^ (j + 1) = p j * (x * y) ^ (j + 1) := fun j => by
    rw [mul_assoc, ← mul_pow]; congr 2; field_simp
  have h3 : E M p (fun j => (x * y) ^ (j + 1) * (x * y) ^ (j + 1)) =
      E M p fun j => (x ^ 2) ^ (j + 1) * (y ^ 2) ^ (j + 1) :=
    sum_congr rfl fun j _ => by
      show p j * ((x * y) ^ (j + 1) * (x * y) ^ (j + 1)) = p j * ((x ^ 2) ^ (j + 1) * (y ^ 2) ^ (j + 1))
      rw [← mul_pow, ← mul_pow]; congr 2; ring
  rw [h3]
  simp only [h1, h2, E]
  linarith

theorem cov_le_H (hp : Law M p) {x y : ℝ} (hx : 0 < x) : cov M p (x ^ 2) (y ^ 2) ≤ H M p (x * y) := by
  rw [← sub_nonneg, H_sub_cov x y hx]
  exact pair_sum_nonneg fun i j hij hj => mul_nonneg (mul_nonneg
    (mul_nonneg (hp.nonneg i (by omega)) (by positivity))
    (mul_nonneg (hp.nonneg j (by omega)) (by positivity))) (mul_self_nonneg _)

/-- Equality in the Cauchy–Schwarz step forces equal frequencies. -/
theorem eq_of_cov_eq_H (hp : Law M p) (hn : Nonconst M p) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : cov M p (x ^ 2) (y ^ 2) = H M p (x * y)) : x = y := by
  obtain ⟨i, j, hij, hj, hpi, hpj⟩ := hn
  by_contra hxy
  have h1 := H_sub_cov (M := M) (p := p) x y hx
  rw [h, sub_self] at h1
  have hw : ∀ k, 0 < (x ^ 2) ^ (k + 1) := fun k => by positivity
  have hr : 0 < y / x := by positivity
  have hr1 : y / x ≠ 1 := fun h => hxy ((div_eq_one_iff_eq hx.ne').1 h).symm
  have hne : (y / x) ^ (i + 1) - (y / x) ^ (j + 1) ≠ 0 := fun h => by
    have := pow_right_injective₀ hr hr1 (sub_eq_zero.1 h)
    omega
  have h2 := pair_sum_pos (n := M + 1) (f := fun i j => p i * (x ^ 2) ^ (i + 1) *
    (p j * (x ^ 2) ^ (j + 1)) * (((y / x) ^ (i + 1) - (y / x) ^ (j + 1)) *
      ((y / x) ^ (i + 1) - (y / x) ^ (j + 1))))
    (fun i j hij hj => mul_nonneg (mul_nonneg (mul_nonneg (hp.nonneg i (by omega)) (hw i).le)
      (mul_nonneg (hp.nonneg j (by omega)) (hw j).le)) (mul_self_nonneg _)) hij (by omega)
    (mul_pos (mul_pos (mul_pos hpi (hw i)) (mul_pos hpj (hw j))) (mul_self_pos.2 hne))
  exact h2.ne h1

/-! ### The Gaussian model -/

/-- The joint characteristic function of a law on the plane. -/
noncomputable def joint (P : Measure (ℝ × ℝ)) (t : ℝ × ℝ) : ℂ :=
  ∫ x, Complex.exp (((t.1 * x.1 + t.2 * x.2 : ℝ) : ℂ) * Complex.I) ∂P

/-- The factorization defect of the characteristic function. -/
noncomputable def Delta (P : Measure (ℝ × ℝ)) (t : ℝ × ℝ) : ℂ :=
  joint P t - charFun (P.map Prod.fst) t.1 * charFun (P.map Prod.snd) t.2

/-- The uniform Fourier dependence measure. -/
noncomputable def D₂ (P : Measure (ℝ × ℝ)) : ℝ := ⨆ t, ‖Delta P t‖

/-- The law of `K`. -/
noncomputable def lawK (M : ℕ) (p : ℕ → ℝ) : Measure ℕ :=
  ∑ j ∈ range (M + 1), ENNReal.ofReal (p j) • Measure.dirac j

/-- The law of `(√W Z₁, √W Z₂)` with `W = 1 + K` and `K, Z₁, Z₂` independent. -/
noncomputable def mixture (M : ℕ) (p : ℕ → ℝ) : Measure (ℝ × ℝ) :=
  ((lawK M p).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).map
    fun x => (√(1 + x.1) * x.2.1, √(1 + x.1) * x.2.2)

theorem lawK_prob (hp : Law M p) : IsProbabilityMeasure (lawK M p) := by
  constructor
  rw [lawK, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j hj => hp.nonneg j (by have := mem_range.1 hj; omega),
    hp.sum, ENNReal.ofReal_one]

theorem integral_lawK (hp : Law M p) (f : ℕ → ℂ) :
    ∫ k, f k ∂(lawK M p) = ∑ j ∈ range (M + 1), (p j : ℂ) * f j := by
  rw [lawK, integral_finsetSum_measure fun j _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (hp.nonneg j (by have := mem_range.1 hj; omega)), Complex.real_smul]

theorem measurable_mix : Measurable
    fun x : ℕ × ℝ × ℝ => (√(1 + (x.1 : ℝ)) * x.2.1, √(1 + (x.1 : ℝ)) * x.2.2) := by
  have h : Measurable fun x : ℕ × ℝ × ℝ => √(1 + (x.1 : ℝ)) :=
    (measurable_from_nat (f := fun n : ℕ => √(1 + (n : ℝ)))).comp measurable_fst
  exact (h.mul (measurable_fst.comp measurable_snd)).prodMk
    (h.mul (measurable_snd.comp measurable_snd))

theorem joint_mixture (hp : Law M p) (t : ℝ × ℝ) : joint (mixture M p) t =
    ((E M p fun j => Real.exp (-t.1 ^ 2 / 2) ^ (j + 1) * Real.exp (-t.2 ^ 2 / 2) ^ (j + 1) : ℝ) : ℂ) := by
  haveI := lawK_prob hp
  have hm : Measurable fun x : ℝ × ℝ =>
      Complex.exp (((t.1 * x.1 + t.2 * x.2 : ℝ) : ℂ) * Complex.I) := by fun_prop
  rw [joint, mixture, integral_map measurable_mix.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ ?_, integral_lawK hp, E]
  · rw [Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul]
    congr 1
    have h1 : ∀ z : ℝ × ℝ, Complex.exp (((t.1 * (√(1 + (j : ℝ)) * z.1) +
        t.2 * (√(1 + (j : ℝ)) * z.2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t.1 * √(1 + (j : ℝ)) : ℝ) : ℂ) * z.1 * Complex.I) *
        Complex.exp (((t.2 * √(1 + (j : ℝ)) : ℝ) : ℂ) * z.2 * Complex.I) := fun z => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : ∀ s : ℝ, ∫ z, Complex.exp (((s * √(1 + (j : ℝ)) : ℝ) : ℂ) * z * Complex.I)
        ∂(gaussianReal 0 1) = Complex.exp (-(s : ℂ) ^ 2 / 2) ^ (j + 1) := fun s => by
      rw [← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_nat_mul]
      congr 1
      have : ((√(1 + (j : ℝ)) : ℝ) : ℂ) ^ 2 = 1 + j := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
      push_cast
      linear_combination (-(s : ℂ) ^ 2 / 2) * this
    refine (integral_congr_ae (.of_forall h1)).trans ?_
    rw [integral_prod_mul (fun z : ℝ => Complex.exp (((t.1 * √(1 + (j : ℝ)) : ℝ) : ℂ) * z * Complex.I))
      (fun z : ℝ => Complex.exp (((t.2 * √(1 + (j : ℝ)) : ℝ) : ℂ) * z * Complex.I)), h2, h2]
    push_cast; rfl
  · refine Integrable.of_bound (hm.comp measurable_mix).aestronglyMeasurable 1 (.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

theorem charFun_fst (P : Measure (ℝ × ℝ)) (s : ℝ) : charFun (P.map Prod.fst) s = joint P (s, 0) := by
  rw [charFun_apply_real, integral_map measurable_fst.aemeasurable
    (by fun_prop : Continuous _).aestronglyMeasurable, joint]
  simp

theorem charFun_snd (P : Measure (ℝ × ℝ)) (s : ℝ) : charFun (P.map Prod.snd) s = joint P (0, s) := by
  rw [charFun_apply_real, integral_map measurable_snd.aemeasurable
    (by fun_prop : Continuous _).aestronglyMeasurable, joint]
  simp

/-- The defect is the covariance of `a ^ W` and `b ^ W`. -/
theorem Delta_mixture (hp : Law M p) (t : ℝ × ℝ) : Delta (mixture M p) t =
    ((cov M p (Real.exp (-t.1 ^ 2 / 2)) (Real.exp (-t.2 ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [Delta, charFun_fst, charFun_snd, joint_mixture hp, joint_mixture hp, joint_mixture hp, cov]
  simp

theorem exp_half (s : ℝ) : Real.exp (-s ^ 2 / 2) = Real.exp (-s ^ 2 / 4) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem norm_Delta (hp : Law M p) (t : ℝ × ℝ) : ‖Delta (mixture M p) t‖ =
    cov M p (Real.exp (-t.1 ^ 2 / 4) ^ 2) (Real.exp (-t.2 ^ 2 / 4) ^ 2) := by
  rw [Delta_mixture hp, Complex.norm_real, Real.norm_eq_abs, exp_half, exp_half, abs_of_nonneg]
  have h : ∀ s : ℝ, Real.exp (-s ^ 2 / 4) ^ 2 ≤ 1 := fun s => by
    rw [← exp_half, Real.exp_le_one_iff]; nlinarith [sq_nonneg s]
  exact cov_nonneg hp (by positivity) (h _) (by positivity) (h _)

theorem exp_prod_mem (s t : ℝ) : 0 < Real.exp (-s ^ 2 / 4) * Real.exp (-t ^ 2 / 4) ∧
    Real.exp (-s ^ 2 / 4) * Real.exp (-t ^ 2 / 4) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [sq_nonneg s, sq_nonneg t]

theorem norm_Delta_le (hp : Law M p) (t : ℝ × ℝ) : ‖Delta (mixture M p) t‖ ≤ D M p := by
  obtain ⟨h0, h1⟩ := exp_prod_mem t.1 t.2
  rw [norm_Delta hp]
  exact (cov_le_H hp (Real.exp_pos _)).trans (H_le_D h0.le h1)

/-- The frequency of an interior point of the profile. -/
theorem norm_Delta_diag (hp : Law M p) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) {t : ℝ × ℝ}
    (ht1 : |t.1| = √(-2 * Real.log u)) (ht2 : |t.2| = √(-2 * Real.log u)) :
    ‖Delta (mixture M p) t‖ = H M p u := by
  have hl : 0 ≤ -2 * Real.log u := by have := Real.log_nonpos h0.le h1; linarith
  have h : ∀ s : ℝ, |s| = √(-2 * Real.log u) → Real.exp (-s ^ 2 / 4) ^ 2 = u := fun s hs => by
    rw [← exp_half, ← sq_abs, hs, Real.sq_sqrt hl]
    rw [show -(-2 * Real.log u) / 2 = Real.log u by ring, Real.exp_log h0]
  rw [norm_Delta hp, h _ ht1, h _ ht2, H_eq_cov]

/-- **Proposition 2.1**, the value. -/
theorem D₂_mixture (hp : Law M p) : D₂ (mixture M p) = D M p := by
  refine le_antisymm (ciSup_le fun t => norm_Delta_le hp t) (D_le fun u h0 h1 => ?_)
  have hb : BddAbove (Set.range fun t => ‖Delta (mixture M p) t‖) :=
    ⟨D M p, by rintro _ ⟨t, rfl⟩; exact norm_Delta_le hp t⟩
  rcases h0.eq_or_lt with rfl | h0
  · rw [H_zero]; exact (norm_nonneg _).trans (le_ciSup hb 0)
  · rw [← norm_Delta_diag hp h0 h1 (t := (√(-2 * Real.log u), √(-2 * Real.log u)))
      (abs_of_nonneg (Real.sqrt_nonneg _)) (abs_of_nonneg (Real.sqrt_nonneg _))]
    exact le_ciSup hb _

/-- **Proposition 2.1**, the maximizing pairs: they are exactly the pairs with
`|t₁| = |t₂| = √(-2 log u)` for a maximizer `u ∈ (0,1)` of the profile. -/
theorem maximizing_pairs (hp : Law M p) (hn : Nonconst M p) (t : ℝ × ℝ) :
    ‖Delta (mixture M p) t‖ = D₂ (mixture M p) ↔ ∃ u, 0 < u ∧ u < 1 ∧ H M p u = D M p ∧
      |t.1| = √(-2 * Real.log u) ∧ |t.2| = √(-2 * Real.log u) := by
  rw [D₂_mixture hp]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := exp_prod_mem t.1 t.2
    rw [norm_Delta hp] at h
    have h2 := cov_le_H (M := M) hp (y := Real.exp (-t.2 ^ 2 / 4)) (Real.exp_pos (-t.1 ^ 2 / 4))
    have h3 := H_le_D (M := M) (p := p) h0.le h1
    have h4 := eq_of_cov_eq_H hp hn (Real.exp_pos _) (Real.exp_pos _)
      (le_antisymm h2 (h3.trans h.ge))
    have h5 : H M p (Real.exp (-t.1 ^ 2 / 4) * Real.exp (-t.2 ^ 2 / 4)) = D M p :=
      le_antisymm h3 (h ▸ h2)
    obtain ⟨h6, h7⟩ := max_interior hp hn h0.le h1 h5
    have h8 := Real.exp_injective h4
    refine ⟨_, h6, h7, h5, ?_, ?_⟩ <;> rw [← Real.exp_add, Real.log_exp, ← Real.sqrt_sq_eq_abs] <;>
      congr 1 <;> linarith
  · rintro ⟨u, h0, h1, h2, h3, h4⟩
    rw [norm_Delta_diag hp h0 h1.le h3 h4, h2]

theorem D₂_pos (hp : Law M p) (hn : Nonconst M p) : 0 < D₂ (mixture M p) := by
  rw [D₂_mixture hp]; exact D_pos hp hn

end CF.P33
