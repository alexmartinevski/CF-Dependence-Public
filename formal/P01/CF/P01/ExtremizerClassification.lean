import CF.P01.FiniteProfileUnsaturated
import CF.P01.UnsaturatedAttainment
import CF.P01.PhaseAlignment
import CF.P01.ContinuousBranch
import CF.P01.EqualAngleRigidity
import CF.P01.TwoProfileUpper

/-!
# P01 A6: exact classification of all extremizing laws

General probability spaces; unequal interior means; both directions; explicit
fair probabilities; deterministic rotations; global d>=3 and separate d=2.
The residual retains unit moduli and the signed affine relation. Accepted A5
sources and the verification pipeline are unchanged. Status is exact-commit CI.
-/
namespace CF.P01.Equality
open MeasureTheory
set_option maxHeartbeats 3000000

theorem norm_sq_cartesian (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem real_of_two_exact_distances (z : ℂ) (R q : ℝ) (hR : 0 < R)
    (h0 : ‖z‖ ^ 2 = q ^ 2) (h1 : ‖z - (R : ℂ)‖ ^ 2 = (R - q) ^ 2) :
    z = (q : ℂ) := by
  have hCart := norm_sq_cartesian z
  have hShift := norm_sq_cartesian (z - (R : ℂ))
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hShift
  have hMul : R * (z.re - q) = 0 := by nlinarith
  have hRe : z.re = q := sub_eq_zero.mp
    ((mul_eq_zero.mp hMul).resolve_left (ne_of_gt hR))
  have hIm : z.im = 0 := by rw [hRe] at hCart; nlinarith [sq_nonneg z.im]
  apply Complex.ext <;> simp [hRe, hIm]

theorem negative_real_of_left_tangency (z : ℂ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hz : ‖z‖ ≤ a)
    (hfar : ‖z - (b : ℂ)‖ = a + b) : z = (-a : ℂ) := by
  have h0 := norm_sq_cartesian z
  have h1 := norm_sq_cartesian (z - (b : ℂ))
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, hfar] at h1
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ a ^ 2 := by
    nlinarith [norm_nonneg z]
  have hrelo : -a ≤ z.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
    linarith
  have hprod : b * (z.re + a) ≤ 0 := by nlinarith
  have hrehi : z.re ≤ -a := by
    by_contra h
    have hp : 0 < b * (z.re + a) := mul_pos hb (by linarith)
    linarith
  have hRe : z.re = -a := le_antisymm hrehi hrelo
  have hIm : z.im = 0 := by rw [hRe] at hsq; nlinarith [sq_nonneg z.im]
  apply Complex.ext <;> simp [hRe, hIm]

theorem unsaturated_angle_equality (u : ℂ) (R θ S : ℝ)
    (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hS0 : 0 < S) (hTotal : θ + S < Real.pi)
    (hu : ‖u‖ ≤ 1)
    (hBudget : ‖u - (R : ℂ)‖ ≤ R - Real.cos S)
    (hEq : Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
        Real.cos θ * ‖u - (R : ℂ)‖ =
        R * Real.cos θ - Real.cos (θ + S)) :
    u = (Real.cos S : ℂ) ∧ ‖u - (R : ℂ)‖ = R - Real.cos S := by
  let t := ‖u - (R : ℂ)‖
  let φ := Real.arccos (R - t)
  have ht : 0 ≤ t := norm_nonneg _
  have hSπ : S < Real.pi := by linarith
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hφS : φ ≤ S := profile_arccos_le_previous_angle R t S
    hS0.le hSπ.le hBudget
  have hxlo : -1 ≤ R - t := by
    have hcos := Real.neg_one_le_cos S
    change t ≤ R - Real.cos S at hBudget
    linarith
  have hxhi : R - t ≤ 1 := by linarith
  have hx : R - t = Real.cos φ := (Real.cos_arccos hxlo hxhi).symm
  have hAbs := profile_reverse_triangle_reference u R t hR0.le rfl
  have hsq : (R - t) ^ 2 ≤ ‖u‖ ^ 2 := by
    have hs : |R - t| ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    simpa using hs
  have hroot : Real.sqrt (1 - ‖u‖ ^ 2) ≤ Real.sin φ := by
    calc
      Real.sqrt (1 - ‖u‖ ^ 2) ≤ Real.sqrt (1 - (R - t) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      _ = Real.sin φ := (Real.sin_arccos (R - t)).symm
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hUpper : Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) + Real.cos θ * t ≤
      R * Real.cos θ - Real.cos (θ + φ) := by
    calc
      _ ≤ Real.sin θ * Real.sin φ + Real.cos θ * t := by
        nlinarith [mul_le_mul_of_nonneg_left hroot hsθ.le]
      _ = _ := profile_angle_addition_identity R t θ φ hx
  have hφeq : φ = S := by
    apply le_antisymm hφS
    by_contra h
    have hlt : θ + φ < θ + S := by linarith
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := θ + φ) (y := θ + S) (by linarith) hTotal.le hlt
    change Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) + Real.cos θ * t =
      R * Real.cos θ - Real.cos (θ + S) at hEq
    linarith
  have hteq : t = R - Real.cos S := by rw [hφeq] at hx; linarith
  have hsqrt : Real.sqrt (1 - ‖u‖ ^ 2) = Real.sin S := by
    change Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) + Real.cos θ * t = _ at hEq
    rw [hteq, Real.cos_add] at hEq
    have hmul : Real.sin θ * (Real.sqrt (1 - ‖u‖ ^ 2) - Real.sin S) = 0 := by
      nlinarith only [hEq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsθ.ne')
  have hnonneg : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hsqroot := Real.sq_sqrt hnonneg
  rw [hsqrt] at hsqroot
  have hunorm : ‖u‖ ^ 2 = Real.cos S ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq S]
  have hdist : ‖u - (R : ℂ)‖ ^ 2 = (R - Real.cos S) ^ 2 := by
    change t ^ 2 = _; rw [hteq]
  exact ⟨real_of_two_exact_distances u R (Real.cos S) hR0 hunorm hdist, hteq⟩

theorem finite_cos_product_gt_cos_sum
    {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (hcard : 2 ≤ s.card)
    (hθ : ∀ i ∈ s, 0 < θ i ∧ θ i < Real.pi / 2)
    (hTotal : (∑ i ∈ s, θ i) < Real.pi) :
    Real.cos (∑ i ∈ s, θ i) < ∏ i ∈ s, Real.cos (θ i) := by
  classical
  obtain ⟨a, ha, b, hb, hba⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  let u := s.erase a
  have hau : a ∉ u := by simp [u]
  have hbu : b ∈ u := Finset.mem_erase.mpr ⟨hba.symm, hb⟩
  have hus : insert a u = s := Finset.insert_erase ha
  have hsub (i : ι) (hi : i ∈ u) : i ∈ s := Finset.mem_of_mem_erase hi
  have hsumpos : 0 < ∑ i ∈ u, θ i :=
    Finset.sum_pos' (fun i hi => (hθ i (hsub i hi)).1.le)
      ⟨b, hbu, (hθ b hb).1⟩
  have hsumlt : (∑ i ∈ u, θ i) < Real.pi := by
    rw [← hus, Finset.sum_insert hau] at hTotal
    linarith [(hθ a ha).1]
  have hprevious := finite_cos_product_ge_cos_sum u θ
    (fun i hi => (hθ i (hsub i hi)).1.le)
    (fun i hi => (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(hθ i (hsub i hi)).1], (hθ i (hsub i hi)).2⟩).le)
    hsumlt.le
  have hca : 0 < Real.cos (θ a) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(hθ a ha).1], (hθ a ha).2⟩
  have hsa : 0 < Real.sin (θ a) := Real.sin_pos_of_pos_of_lt_pi
    (hθ a ha).1 (by linarith [(hθ a ha).2, Real.pi_pos])
  have hsu : 0 < Real.sin (∑ i ∈ u, θ i) :=
    Real.sin_pos_of_pos_of_lt_pi hsumpos hsumlt
  have hp := mul_le_mul_of_nonneg_left hprevious hca.le
  rw [← hus, Finset.sum_insert hau, Finset.prod_insert hau, Real.cos_add]
  nlinarith [mul_pos hsa hsu]

noncomputable def residual (a b c : ℝ) (w z : ℂ) : ℝ :=
  ‖(a : ℂ) * w + (b : ℂ) * star z - (c : ℂ)‖ ^ 2 +
    a ^ 2 * (1 - ‖w‖ ^ 2) + b ^ 2 * (1 - ‖z‖ ^ 2)

theorem residual_expansion (a b c : ℝ) (w z : ℂ) :
    residual a b c w z = a ^ 2 + b ^ 2 + c ^ 2 +
      2 * a * b * (w * z).re - 2 * a * c * w.re - 2 * b * c * z.re := by
  simp [residual, norm_sq_cartesian, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem residual_nonneg (a b c : ℝ) (w z : ℂ)
    (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) : 0 ≤ residual a b c w z := by
  have hw2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact add_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) hw2)) (mul_nonneg (sq_nonneg _) hz2)

theorem residual_zero_iff (a b c : ℝ) (w z : ℂ) (ha : 0 < a) (hb : 0 < b)
    (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    residual a b c w z = 0 ↔
      ‖w‖ = 1 ∧ ‖z‖ = 1 ∧ (a : ℂ) * w + (b : ℂ) * star z = (c : ℂ) := by
  constructor
  · intro heq
    have hw2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hA := mul_nonneg (sq_nonneg a) hw2
    have hB := mul_nonneg (sq_nonneg b) hz2
    have hC := sq_nonneg ‖(a : ℂ) * w + (b : ℂ) * star z - (c : ℂ)‖
    unfold residual at heq
    have haw : a ^ 2 * (1 - ‖w‖ ^ 2) = 0 := by linarith
    have hbz : b ^ 2 * (1 - ‖z‖ ^ 2) = 0 := by linarith
    have hw' := (mul_eq_zero.mp haw).resolve_left (pow_ne_zero 2 ha.ne')
    have hz' := (mul_eq_zero.mp hbz).resolve_left (pow_ne_zero 2 hb.ne')
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hz1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    have hnorm : ‖(a : ℂ) * w + (b : ℂ) * star z - (c : ℂ)‖ = 0 := by
      nlinarith [norm_nonneg ((a : ℂ) * w + (b : ℂ) * star z - (c : ℂ))]
    exact ⟨hw1, hz1, sub_eq_zero.mp (norm_eq_zero.mp hnorm)⟩
  · rintro ⟨hw1, hz1, hlin⟩
    unfold residual
    rw [hlin]
    simp [hw1, hz1]

theorem affine_of_three_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W Z : Ω → ℂ) (hW : Measurable W) (hZ : Measurable Z)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (a b c u r v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (har : a ^ 2 + r ^ 2 = 1) (hbu : b ^ 2 + u ^ 2 = 1)
    (hc : c = a * u + b * r) (hv : v = u * r - a * b)
    (hMeanW : (∫ ω, W ω ∂μ) = (u : ℂ))
    (hMeanZ : (∫ ω, Z ω ∂μ) = (r : ℂ))
    (hJoint : (∫ ω, W ω * Z ω ∂μ) = (v : ℂ)) :
    ∀ᵐ ω ∂μ, ‖W ω‖ = 1 ∧ ‖Z ω‖ = 1 ∧
      (a : ℂ) * W ω + (b : ℂ) * star (Z ω) = (c : ℂ) := by
  have hIW := unitDisk_integrable μ W hW hBW
  have hIZ := unitDisk_integrable μ Z hZ hBZ
  have hIP := unitDisk_integrable_product μ W Z hW hZ hBW hBZ
  have hiW : (∫ ω, (W ω).re ∂μ) = u := by
    calc
      (∫ ω, (W ω).re ∂μ) = (∫ ω, W ω ∂μ).re := integral_re hIW
      _ = u := congrArg Complex.re hMeanW
  have hiZ : (∫ ω, (Z ω).re ∂μ) = r := by
    calc
      (∫ ω, (Z ω).re ∂μ) = (∫ ω, Z ω ∂μ).re := integral_re hIZ
      _ = r := congrArg Complex.re hMeanZ
  have hiP : (∫ ω, (W ω * Z ω).re ∂μ) = v := by
    calc
      (∫ ω, (W ω * Z ω).re ∂μ) = (∫ ω, W ω * Z ω ∂μ).re := integral_re hIP
      _ = v := congrArg Complex.re hJoint
  have h0 : Integrable (fun _ω : Ω => a ^ 2 + b ^ 2 + c ^ 2) μ := integrable_const _
  have h1 : Integrable (fun ω => 2 * a * b * (W ω * Z ω).re) μ := hIP.re.const_mul _
  have h2 : Integrable (fun ω => 2 * a * c * (W ω).re) μ := hIW.re.const_mul _
  have h3 : Integrable (fun ω => 2 * b * c * (Z ω).re) μ := hIZ.re.const_mul _
  have hExpanded : Integrable (fun ω => a ^ 2 + b ^ 2 + c ^ 2 +
      2 * a * b * (W ω * Z ω).re - 2 * a * c * (W ω).re -
      2 * b * c * (Z ω).re) μ := ((h0.add h1).sub h2).sub h3
  have hIR : Integrable (fun ω => residual a b c (W ω) (Z ω)) μ := by
    simpa only [residual_expansion] using hExpanded
  have hIntegral : (∫ ω, residual a b c (W ω) (Z ω) ∂μ) = 0 := by
    simp_rw [residual_expansion]
    rw [integral_sub
      (f := fun ω => a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * (W ω * Z ω).re -
        2 * a * c * (W ω).re)
      (g := fun ω => 2 * b * c * (Z ω).re) ((h0.add h1).sub h2) h3,
      integral_sub
        (f := fun ω => a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * (W ω * Z ω).re)
        (g := fun ω => 2 * a * c * (W ω).re) (h0.add h1) h2,
      integral_add (f := fun _ω : Ω => a ^ 2 + b ^ 2 + c ^ 2)
        (g := fun ω => 2 * a * b * (W ω * Z ω).re) h0 h1]
    simp only [integral_const_mul, hiW, hiZ, hiP, integral_const]
    have hMass : μ.real Set.univ = 1 := by simp
    rw [hMass]
    simp only [one_smul]
    rw [hc, hv]
    nlinarith only [congrArg (fun x : ℝ => a ^ 2 * x) hbu,
      congrArg (fun x : ℝ => b ^ 2 * x) har]
  have hRnonneg : ∀ᵐ ω ∂μ, 0 ≤ residual a b c (W ω) (Z ω) := by
    filter_upwards [hBW, hBZ] with ω hw hz
    exact residual_nonneg a b c (W ω) (Z ω) hw hz
  have hRzero := (integral_eq_zero_iff_of_nonneg_ae hRnonneg hIR).mp hIntegral
  filter_upwards [hBW, hBZ, hRzero] with ω hw hz hr
  exact (residual_zero_iff a b c (W ω) (Z ω) ha hb hw hz).mp hr

theorem real_part_of_unit_affine (w z : ℂ) (a b c r : ℝ)
    (hb : 0 < b) (hc : 0 < c) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hlin : (a : ℂ) * w + (b : ℂ) * star z = (c : ℂ))
    (hidentity : c ^ 2 + b ^ 2 - a ^ 2 = 2 * b * c * r) : z.re = r := by
  have hnorm : ‖(c : ℂ) - (b : ℂ) * star z‖ ^ 2 = a ^ 2 := by
    have he : (c : ℂ) - (b : ℂ) * star z = (a : ℂ) * w := by
      linear_combination -hlin
    rw [he, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hzsq := norm_sq_cartesian z
  rw [hz] at hzsq
  rw [norm_sq_cartesian] at hnorm
  simp [Complex.mul_re, Complex.mul_im] at hnorm
  have hprod : (b * c) * (z.re - r) = 0 := by
    nlinarith only [hnorm, hidentity, congrArg (fun x : ℝ => b ^ 2 * x) hzsq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_pos hb hc).ne')

theorem covariance_sine_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W Z : Ω → ℂ) (hW : Measurable W) (hZ : Measurable Z)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (θ : ℝ) (hs : 0 ≤ Real.sin θ)
    (hMeanZ : (∫ ω, Z ω ∂μ) = (Real.cos θ : ℂ)) :
    ‖pairDefect μ W Z‖ ≤
      Real.sin θ * Real.sqrt (1 - ‖∫ ω, W ω ∂μ‖ ^ 2) := by
  have hIW := unitDisk_integrable μ W hW hBW
  have hMeanBound := complex_mean_norm_le_one μ W hIW hBW
  have hNonneg : 0 ≤ 1 - ‖∫ ω, W ω ∂μ‖ ^ 2 := by
    nlinarith [norm_nonneg (∫ ω, W ω ∂μ)]
  have hSq := complex_unitDisk_covariance_sq_le μ W Z hW hZ hBW hBZ
  rw [hMeanZ, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hSq
  have hroot := Real.sq_sqrt hNonneg
  have hpos := mul_nonneg hs (Real.sqrt_nonneg (1 - ‖∫ ω, W ω ∂μ‖ ^ 2))
  have hTrig := Real.sin_sq_add_cos_sq θ
  have hEq : (Real.sin θ * Real.sqrt (1 - ‖∫ ω, W ω ∂μ‖ ^ 2)) ^ 2 =
      (1 - ‖∫ ω, W ω ∂μ‖ ^ 2) * (1 - Real.cos θ ^ 2) := by
    rw [mul_pow, hroot]
    nlinarith [congrArg (fun x : ℝ => (1 - ‖∫ ω, W ω ∂μ‖ ^ 2) * x) hTrig]
  nlinarith [norm_nonneg (pairDefect μ W Z)]

theorem step_exact_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W Z : Ω → ℂ) (hW : Measurable W) (hZ : Measurable Z)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (R θ S : ℝ) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hS0 : 0 < S) (hTotal : θ + S < Real.pi)
    (hGap : Real.cos S < R)
    (hMeanZ : (∫ ω, Z ω ∂μ) = (Real.cos θ : ℂ))
    (hBudget : ‖(∫ ω, W ω ∂μ) - (R : ℂ)‖ ≤ R - Real.cos S)
    (hSharp : ‖(∫ ω, W ω * Z ω ∂μ) - ((R * Real.cos θ : ℝ) : ℂ)‖ =
      R * Real.cos θ - Real.cos (θ + S)) :
    (∫ ω, W ω ∂μ) = (Real.cos S : ℂ) ∧
    (∫ ω, W ω * Z ω ∂μ) = (Real.cos (θ + S) : ℂ) := by
  let u : ℂ := ∫ ω, W ω ∂μ
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
  have hsS : 0 < Real.sin S := Real.sin_pos_of_pos_of_lt_pi hS0 (by linarith)
  have huBound : ‖u‖ ≤ 1 := complex_mean_norm_le_one μ W
    (unitDisk_integrable μ W hW hBW) hBW
  have hCov := covariance_sine_bound μ W Z hW hZ hBW hBZ θ hsθ.le hMeanZ
  have hSplit := last_coordinate_defect_bound μ W Z (R : ℂ)
    (Real.cos θ) hcθ.le hMeanZ
  have hUpper := profile_unsaturated_complex_angle_step u R ‖u - (R : ℂ)‖ θ S
    hR0.le hR1 (norm_nonneg _) hθ0.le hS0.le hTotal.le hBudget rfl
  have hAngleEq : Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) +
      Real.cos θ * ‖u - (R : ℂ)‖ = R * Real.cos θ - Real.cos (θ + S) := by
    have hSharp' : ‖(∫ ω, W ω * Z ω ∂μ) - (R : ℂ) * (Real.cos θ : ℂ)‖ =
        R * Real.cos θ - Real.cos (θ + S) := by
      simpa only [← Complex.ofReal_mul] using hSharp
    change ‖pairDefect μ W Z‖ ≤ Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) at hCov
    change ‖(∫ ω, W ω * Z ω ∂μ) - (R : ℂ) * (Real.cos θ : ℂ)‖ ≤
      ‖pairDefect μ W Z‖ + Real.cos θ * ‖u - (R : ℂ)‖ at hSplit
    linarith
  obtain ⟨hu, ht⟩ := unsaturated_angle_equality u R θ S hR0 hR1 hθ0 hθpi
    hS0 hTotal huBound hBudget hAngleEq
  have hroot : Real.sqrt (1 - ‖u‖ ^ 2) = Real.sin S := by
    rw [hu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have he : 1 - Real.cos S ^ 2 = Real.sin S ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq S]
    rw [he, Real.sqrt_sq_eq_abs, abs_of_pos hsS]
  have hCov' : ‖pairDefect μ W Z‖ ≤ Real.sin θ * Real.sin S := by
    change ‖pairDefect μ W Z‖ ≤ Real.sin θ * Real.sqrt (1 - ‖u‖ ^ 2) at hCov
    rwa [hroot] at hCov
  have hsplit : (∫ ω, W ω * Z ω ∂μ) - ((R * Real.cos θ : ℝ) : ℂ) =
      pairDefect μ W Z - ((Real.cos θ * (R - Real.cos S) : ℝ) : ℂ) := by
    simp only [pairDefect, hMeanZ]
    change (∫ ω, W ω * Z ω ∂μ) - ((R * Real.cos θ : ℝ) : ℂ) =
      (∫ ω, W ω * Z ω ∂μ) - u * (Real.cos θ : ℂ) -
        ((Real.cos θ * (R - Real.cos S) : ℝ) : ℂ)
    rw [hu]
    push_cast
    ring
  have hFar : ‖pairDefect μ W Z - ((Real.cos θ * (R - Real.cos S) : ℝ) : ℂ)‖ =
      Real.sin θ * Real.sin S + Real.cos θ * (R - Real.cos S) := by
    rw [← hsplit, hSharp, Real.cos_add]
    ring
  have hA := negative_real_of_left_tangency (pairDefect μ W Z)
    (Real.sin θ * Real.sin S) (Real.cos θ * (R - Real.cos S))
    (mul_pos hsθ hsS).le (mul_pos hcθ (sub_pos.mpr hGap)) hCov' hFar
  refine ⟨hu, ?_⟩
  unfold pairDefect at hA
  change (∫ ω, W ω * Z ω ∂μ) - u * (∫ ω, Z ω ∂μ) = _ at hA
  rw [hu, hMeanZ] at hA
  rw [Real.cos_add]
  push_cast at hA ⊢
  linear_combination hA

theorem star_mul_of_unit (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  have hs := norm_sq_cartesian z
  rw [hz] at hs
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem step_coordinate_rigidity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W Z : Ω → ℂ) (hW : Measurable W) (hZ : Measurable Z)
    (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (R θ S : ℝ) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hS0 : 0 < S) (hTotal : θ + S < Real.pi)
    (hGap : Real.cos S < R)
    (hMeanZ : (∫ ω, Z ω ∂μ) = (Real.cos θ : ℂ))
    (hBudget : ‖(∫ ω, W ω ∂μ) - (R : ℂ)‖ ≤ R - Real.cos S)
    (hSharp : ‖(∫ ω, W ω * Z ω ∂μ) - ((R * Real.cos θ : ℝ) : ℂ)‖ =
      R * Real.cos θ - Real.cos (θ + S)) :
    (∫ ω, W ω * Z ω ∂μ) = (Real.cos (θ + S) : ℂ) ∧
    (∀ᵐ ω ∂μ, ‖W ω‖ = 1 ∧ ‖Z ω‖ = 1 ∧ (Z ω).re = Real.cos θ ∧
      (Real.sin θ : ℂ) * (W ω * Z ω) =
        (Real.sin (θ + S) : ℂ) * Z ω - (Real.sin S : ℂ)) := by
  obtain ⟨hu, hj⟩ := step_exact_moments μ W Z hW hZ hBW hBZ R θ S
    hR0 hR1 hθ0 hθpi hS0 hTotal hGap hMeanZ hBudget hSharp
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsS : 0 < Real.sin S := Real.sin_pos_of_pos_of_lt_pi hS0 (by linarith)
  have hsT : 0 < Real.sin (θ + S) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hTotal
  have hAffine := affine_of_three_moments μ W Z hW hZ hBW hBZ
    (Real.sin θ) (Real.sin S) (Real.sin (θ + S)) (Real.cos S) (Real.cos θ)
    (Real.cos (θ + S)) hsθ hsS (Real.sin_sq_add_cos_sq θ)
    (Real.sin_sq_add_cos_sq S) (by rw [Real.sin_add]; ring)
    (by rw [Real.cos_add]; ring) hu hMeanZ hj
  have hIdentity : Real.sin (θ + S) ^ 2 + Real.sin S ^ 2 - Real.sin θ ^ 2 =
      2 * Real.sin S * Real.sin (θ + S) * Real.cos θ := by
    rw [Real.sin_add]
    nlinarith [congrArg (fun x : ℝ => Real.sin θ ^ 2 * x) (Real.sin_sq_add_cos_sq S),
      congrArg (fun x : ℝ => Real.sin S ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]
  refine ⟨hj, ?_⟩
  filter_upwards [hAffine] with ω hw
  rcases hw with ⟨hw1, hz1, hlin⟩
  have hre := real_part_of_unit_affine (W ω) (Z ω) (Real.sin θ) (Real.sin S)
    (Real.sin (θ + S)) (Real.cos θ) hsS hsT hw1 hz1 hlin hIdentity
  refine ⟨hw1, hz1, hre, ?_⟩
  have hconj := star_mul_of_unit (Z ω) hz1
  calc
    (Real.sin θ : ℂ) * (W ω * Z ω) =
        ((Real.sin θ : ℂ) * W ω + (Real.sin S : ℂ) * star (Z ω)) * Z ω -
          (Real.sin S : ℂ) * (star (Z ω) * Z ω) := by ring
    _ = (Real.sin (θ + S) : ℂ) * Z ω - (Real.sin S : ℂ) := by
      rw [hlin, hconj, mul_one]

def FairSign {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ε : Ω → ℝ) : Prop :=
  Measurable ε ∧ (∀ᵐ ω ∂μ, ε ω = 1 ∨ ε ω = -1) ∧
    μ.real {ω | ε ω = 1} = 1 / 2 ∧ μ.real {ω | ε ω = -1} = 1 / 2

noncomputable def signedPhase (θ e : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + ((e * Real.sin θ : ℝ) : ℂ) * Complex.I

@[simp] theorem signedPhase_re (θ e : ℝ) : (signedPhase θ e).re = Real.cos θ := by
  simp only [signedPhase, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
@[simp] theorem signedPhase_im (θ e : ℝ) : (signedPhase θ e).im = e * Real.sin θ := by
  simp only [signedPhase, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
@[simp] theorem signedPhase_zero (e : ℝ) : signedPhase 0 e = 1 := by simp [signedPhase]

theorem signedPhase_mul (x y e : ℝ) (he : e ^ 2 = 1) :
    signedPhase x e * signedPhase y e = signedPhase (x + y) e := by
  apply Complex.ext
  · simp only [Complex.mul_re, signedPhase_re, signedPhase_im, Real.cos_add]
    nlinarith [congrArg (fun t : ℝ => t * (Real.sin x * Real.sin y)) he]
  · simp only [Complex.mul_im, signedPhase_re, signedPhase_im, Real.sin_add]
    ring

theorem signedPhase_finite_product {ι : Type*} (s : Finset ι) (θ : ι → ℝ)
    (e : ℝ) (he : e ^ 2 = 1) :
    (∏ i ∈ s, signedPhase (θ i) e) = signedPhase (∑ i ∈ s, θ i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, signedPhase_mul _ _ _ he]

theorem sign_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Ω → ℝ) (hm : Measurable ε) (hs : ∀ᵐ ω ∂μ, ε ω = 1 ∨ ε ω = -1) :
    Integrable ε μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hs] with ω hω
  rcases hω with h | h <;> simp [h]

theorem sign_mean_formula
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Ω → ℝ) (hm : Measurable ε) (hs : ∀ᵐ ω ∂μ, ε ω = 1 ∨ ε ω = -1) :
    (∫ ω, ε ω ∂μ) = 2 * μ.real {ω | ε ω = 1} - 1 := by
  let A : Set Ω := {ω | ε ω = 1}
  have hA : MeasurableSet A := measurableSet_eq_fun hm measurable_const
  have hI : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hEq : ε =ᵐ[μ] (fun ω => 2 * A.indicator (fun _ : Ω => (1 : ℝ)) ω - 1) := by
    filter_upwards [hs] with ω hω
    rcases hω with h | h <;> norm_num [Set.indicator, A, h]
  calc
    (∫ ω, ε ω ∂μ) = ∫ ω, 2 * A.indicator (fun _ : Ω => (1 : ℝ)) ω - 1 ∂μ :=
      integral_congr_ae hEq
    _ = 2 * μ.real A - 1 := by
      rw [integral_sub (hI.const_mul 2) (integrable_const 1), integral_const_mul,
        integral_indicator hA]
      simp
    _ = _ := rfl

theorem fairSign_of_zero_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : Ω → ℝ) (hm : Measurable ε) (hs : ∀ᵐ ω ∂μ, ε ω = 1 ∨ ε ω = -1)
    (hmean : (∫ ω, ε ω ∂μ) = 0) : FairSign μ ε := by
  have hpos := sign_mean_formula μ ε hm hs
  have hn : ∀ᵐ ω ∂μ, -ε ω = 1 ∨ -ε ω = -1 := by
    filter_upwards [hs] with ω hω
    rcases hω with h | h <;> simp [h]
  have hneg := sign_mean_formula μ (fun ω => -ε ω) hm.neg hn
  rw [integral_neg, hmean] at hneg
  have hset : {ω | -ε ω = 1} = {ω | ε ω = -1} := by
    ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [hset] at hneg
  exact ⟨hm, hs, by linarith, by linarith⟩

theorem FairSign.mean_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ε : Ω → ℝ} (h : FairSign μ ε) : (∫ ω, ε ω ∂μ) = 0 := by
  rw [sign_mean_formula μ ε h.1 h.2.1, h.2.2.1]
  norm_num

theorem signedPhase_eq_exp (θ e : ℝ) (he : e = 1 ∨ e = -1) :
    signedPhase θ e = Complex.exp (((e * θ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases he with h | h <;>
    simp only [signedPhase, h, one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]

theorem common_sign_joint_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (θ : Fin d → ℝ) (ε : Ω → ℝ) (hf : FairSign μ ε) :
    (∫ ω, ∏ i : Fin d, signedPhase (θ i) (ε ω) ∂μ) =
      (Real.cos (∑ i : Fin d, θ i) : ℂ) := by
  have hEq : (fun ω => ∏ i : Fin d, signedPhase (θ i) (ε ω)) =ᵐ[μ]
      (fun ω => signedPhase (∑ i : Fin d, θ i) (ε ω)) := by
    filter_upwards [hf.2.1] with ω hω
    have hs : ε ω ^ 2 = 1 := by rcases hω with h | h <;> simp [h]
    exact signedPhase_finite_product Finset.univ θ (ε ω) hs
  have hI := sign_integrable μ ε hf.1 hf.2.1
  have hIC : Integrable (fun ω => ((ε ω : ℝ) : ℂ)) μ := hI.ofReal
  have hIP : Integrable (fun ω => ((ε ω * Real.sin (∑ i, θ i) : ℝ) : ℂ) * Complex.I) μ := by
    simpa only [Complex.ofReal_mul] using
      (hIC.mul_const (Real.sin (∑ i, θ i) : ℂ)).mul_const Complex.I
  have hεC : (∫ ω, (ε ω : ℂ) ∂μ) = 0 := by
    calc
      (∫ ω, (ε ω : ℂ) ∂μ) = ((∫ ω, ε ω ∂μ : ℝ) : ℂ) := integral_complex_ofReal
      _ = 0 := by rw [FairSign.mean_zero μ hf]; rfl
  rw [integral_congr_ae hEq]
  simp only [signedPhase]
  rw [integral_add (integrable_const _) hIP, integral_mul_const]
  simp only [Complex.ofReal_mul]
  rw [integral_mul_const, hεC]
  simp

def CommonSignLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Z : Fin d → Ω → ℂ) (θ : Fin d → ℝ) : Prop :=
  ∃ ε : Ω → ℝ, FairSign μ ε ∧
    ∀ᵐ ω ∂μ, ∀ i : Fin d, Z i ω = signedPhase (θ i) (ε ω)

theorem family_coordinate_rigidity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (Z : Fin d → Ω → ℂ) (θ : Fin d → ℝ)
    (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi / 2)
    (hMean : ∀ i, (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ))
    (hTotal : (∑ i : Fin d, θ i) < Real.pi)
    (hSharp : ‖factorizationDefect μ Z‖ =
      (∏ i : Fin d, Real.cos (θ i)) - Real.cos (∑ i : Fin d, θ i))
    (k : Fin d) :
    (∫ ω, ∏ i : Fin d, Z i ω ∂μ) = (Real.cos (∑ i : Fin d, θ i) : ℂ) ∧
    (∀ᵐ ω ∂μ, ‖Z k ω‖ = 1 ∧ (Z k ω).re = Real.cos (θ k) ∧
      (Real.sin (θ k) : ℂ) * (∏ i : Fin d, Z i ω) =
        (Real.sin (∑ i : Fin d, θ i) : ℂ) * Z k ω -
          (Real.sin (∑ i ∈ Finset.univ.erase k, θ i) : ℂ)) := by
  classical
  let s : Finset (Fin d) := Finset.univ.erase k
  let W : Ω → ℂ := fun ω => ∏ i ∈ s, Z i ω
  let R : ℝ := ∏ i ∈ s, Real.cos (θ i)
  let S : ℝ := ∑ i ∈ s, θ i
  have hks : k ∉ s := by simp [s]
  have hInsert : insert k s = Finset.univ := Finset.insert_erase (Finset.mem_univ k)
  have hSum : θ k + S = ∑ i : Fin d, θ i := by
    calc
      θ k + S = ∑ i ∈ insert k s, θ i := (Finset.sum_insert hks).symm
      _ = _ := by rw [hInsert]
  have hRprod : R * Real.cos (θ k) = ∏ i : Fin d, Real.cos (θ i) := by
    calc
      R * Real.cos (θ k) = ∏ i ∈ insert k s, Real.cos (θ i) := by
        rw [Finset.prod_insert hks]; ring
      _ = _ := by rw [hInsert]
  have hProd (ω : Ω) : W ω * Z k ω = ∏ i : Fin d, Z i ω := by
    simpa only [hInsert] using (finite_complex_product_insert s k hks Z ω).symm
  have hCard : 2 ≤ s.card := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hNE : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hNE
  have hS0 : 0 < S := Finset.sum_pos'
    (fun i hi => (hθ i).1.le) ⟨j, hj, (hθ j).1⟩
  have hT : θ k + S < Real.pi := by rw [hSum]; exact hTotal
  have hSπ : S < Real.pi := by linarith [(hθ k).1]
  have hc (i : Fin d) : 0 < Real.cos (θ i) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ i).1, Real.pi_pos], (hθ i).2⟩
  have hR0 : 0 < R := Finset.prod_pos (fun i hi => hc i)
  have hR1 : R ≤ 1 := (finite_product_real_unit_interval s (fun i => Real.cos (θ i))
    (fun i hi => ⟨(hc i).le, Real.cos_le_one _⟩)).2
  have hGap : Real.cos S < R := finite_cos_product_gt_cos_sum s θ hCard
    (fun i hi => hθ i) hSπ
  have hW : Measurable W := measurable_finite_complex_product s Z (fun i hi => hMeas i)
  have hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1 :=
    finite_complex_product_unitDisk μ s Z (fun i hi => hBound i)
  have hBudget : ‖(∫ ω, W ω ∂μ) - (R : ℂ)‖ ≤ R - Real.cos S :=
    finite_profile_unsaturated_upper μ s Z θ (fun i hi => hMeas i)
      (fun i hi => hBound i) (fun i hi => ⟨(hθ i).1.le, (hc i).le⟩)
      (fun i hi => hMean i) hSπ.le
  have hCast : (∏ i : Fin d, (Real.cos (θ i) : ℂ)) =
      ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by norm_cast
  have hDef : factorizationDefect μ Z = (∫ ω, ∏ i : Fin d, Z i ω ∂μ) -
      ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by
    unfold factorizationDefect
    simp_rw [hMean]
    rw [hCast]
  have hSharpStep : ‖(∫ ω, W ω * Z k ω ∂μ) - ((R * Real.cos (θ k) : ℝ) : ℂ)‖ =
      R * Real.cos (θ k) - Real.cos (θ k + S) := by
    simp_rw [hProd]
    rw [hRprod, hSum, ← hDef]
    exact hSharp
  obtain ⟨hJoint, hRig⟩ := step_coordinate_rigidity μ W (Z k) hW (hMeas k)
    hBW (hBound k) R (θ k) S hR0 hR1 (hθ k).1 (hθ k).2
    hS0 hT hGap (hMean k) hBudget hSharpStep
  refine ⟨?_, ?_⟩
  · simpa only [hProd, hSum] using hJoint
  · filter_upwards [hRig] with ω hω
    refine ⟨hω.2.1, hω.2.2.1, ?_⟩
    simpa only [hProd, hSum] using hω.2.2.2

theorem commonSignLaw_of_profile_equality
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (Z : Fin d → Ω → ℂ) (θ : Fin d → ℝ)
    (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi / 2)
    (hMean : ∀ i, (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ))
    (hTotal : (∑ i : Fin d, θ i) < Real.pi)
    (hSharp : ‖factorizationDefect μ Z‖ =
      (∏ i : Fin d, Real.cos (θ i)) - Real.cos (∑ i : Fin d, θ i)) :
    CommonSignLaw μ Z θ := by
  let k : Fin d := ⟨0, by omega⟩
  let P : Ω → ℂ := fun ω => ∏ i : Fin d, Z i ω
  let S : ℝ := ∑ i : Fin d, θ i
  have hS0 : 0 < S := Finset.sum_pos' (fun i hi => (hθ i).1.le)
    ⟨k, Finset.mem_univ k, (hθ k).1⟩
  have hsS : 0 < Real.sin S := Real.sin_pos_of_pos_of_lt_pi hS0 hTotal
  let ε : Ω → ℝ := fun ω => (P ω).im / Real.sin S
  have hPm : Measurable P := measurable_finite_complex_product Finset.univ Z
    (fun i hi => hMeas i)
  have hPI : Integrable P μ := finite_complex_product_integrable μ Finset.univ Z
    (fun i hi => hMeas i) (fun i hi => hBound i)
  have hεm : Measurable ε := by dsimp [ε]; fun_prop
  have hFacts := family_coordinate_rigidity μ hd Z θ hMeas hBound hθ hMean hTotal hSharp
  have hJoint : (∫ ω, P ω ∂μ) = (Real.cos S : ℂ) := (hFacts k).1
  have hAll : ∀ᵐ ω ∂μ, ∀ i : Fin d,
      ‖Z i ω‖ = 1 ∧ (Z i ω).re = Real.cos (θ i) ∧
      (Real.sin (θ i) : ℂ) * P ω = (Real.sin S : ℂ) * Z i ω -
        (Real.sin (∑ j ∈ Finset.univ.erase i, θ j) : ℂ) :=
    ae_all_iff.mpr (fun i => (hFacts i).2)
  have hRep : ∀ᵐ ω ∂μ, ∀ i : Fin d, Z i ω = signedPhase (θ i) (ε ω) := by
    filter_upwards [hAll] with ω hω
    intro i
    have hIm := congrArg Complex.im (hω i).2.2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, zero_mul, add_zero, sub_zero] at hIm
    apply Complex.ext
    · simpa only [signedPhase_re] using (hω i).2.1
    · rw [signedPhase_im]
      dsimp [ε]
      field_simp [hsS.ne']
      nlinarith only [hIm]
  have hSign : ∀ᵐ ω ∂μ, ε ω = 1 ∨ ε ω = -1 := by
    filter_upwards [hAll, hRep] with ω hω he
    have hnorm := norm_sq_cartesian (Z k ω)
    have hre := (hω k).2.1
    have him : (Z k ω).im = ε ω * Real.sin (θ k) := by
      simpa only [signedPhase_im] using congrArg Complex.im (he k)
    rw [(hω k).1, hre, him] at hnorm
    have hsθ : 0 < Real.sin (θ k) := Real.sin_pos_of_pos_of_lt_pi
      (hθ k).1 (by linarith [(hθ k).2, Real.pi_pos])
    have hprod : Real.sin (θ k) ^ 2 * (ε ω ^ 2 - 1) = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ k)]
    have he2 := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hsθ.ne')
    have hf : (ε ω - 1) * (ε ω + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with hp | hn
    · left; linarith
    · right; linarith
  have hMeanε : (∫ ω, ε ω ∂μ) = 0 := by
    change (∫ ω, (P ω).im / Real.sin S ∂μ) = 0
    simp only [div_eq_mul_inv]
    have hImIntegral : (∫ ω, (P ω).im ∂μ) = (∫ ω, P ω ∂μ).im := integral_im hPI
    rw [integral_mul_const, hImIntegral, hJoint]
    simp
  exact ⟨ε, fairSign_of_zero_mean μ ε hεm hSign hMeanε, hRep⟩

theorem profile_equality_iff_commonSignLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (Z : Fin d → Ω → ℂ) (θ : Fin d → ℝ)
    (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi / 2)
    (hMean : ∀ i, (∫ ω, Z i ω ∂μ) = (Real.cos (θ i) : ℂ))
    (hTotal : (∑ i : Fin d, θ i) < Real.pi) :
    ‖factorizationDefect μ Z‖ =
      (∏ i : Fin d, Real.cos (θ i)) - Real.cos (∑ i : Fin d, θ i) ↔
      CommonSignLaw μ Z θ := by
  constructor
  · exact commonSignLaw_of_profile_equality μ hd Z θ hMeas hBound hθ hMean hTotal
  · rintro ⟨ε, hf, hRep⟩
    have hJoint : (∫ ω, ∏ i : Fin d, Z i ω ∂μ) =
        (Real.cos (∑ i : Fin d, θ i) : ℂ) := by
      calc
        (∫ ω, ∏ i : Fin d, Z i ω ∂μ) =
            ∫ ω, ∏ i : Fin d, signedPhase (θ i) (ε ω) ∂μ := by
              apply integral_congr_ae
              filter_upwards [hRep] with ω hω
              exact Finset.prod_congr rfl (fun i hi => hω i)
        _ = _ := common_sign_joint_mean μ θ ε hf
    have hge := finite_cos_product_ge_cos_sum Finset.univ θ
      (fun i hi => (hθ i).1.le)
      (fun i hi => (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(hθ i).1, Real.pi_pos], (hθ i).2⟩).le) hTotal.le
    have hCast : (∏ i : Fin d, (Real.cos (θ i) : ℂ)) =
        ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by norm_cast
    unfold factorizationDefect
    simp_rw [hMean]
    rw [hJoint, hCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith only [hge])]
    ring

theorem prescribed_unequal_equality
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (Z : Fin d → Ω → ℂ) (r : Fin d → ℝ)
    (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hMean : ∀ i, (∫ ω, Z i ω ∂μ) = (r i : ℂ))
    (hTotal : (∑ i : Fin d, Real.arccos (r i)) < Real.pi) :
    ‖factorizationDefect μ Z‖ = (∏ i : Fin d, r i) -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) ↔
      CommonSignLaw μ Z (fun i => Real.arccos (r i)) := by
  have hθ (i : Fin d) : 0 < Real.arccos (r i) ∧ Real.arccos (r i) < Real.pi / 2 :=
    ⟨Real.arccos_pos.mpr (hr i).2, Real.arccos_lt_pi_div_two.mpr (hr i).1⟩
  have hc (i : Fin d) : Real.cos (Real.arccos (r i)) = r i :=
    Real.cos_arccos (by linarith [(hr i).1]) (hr i).2.le
  have hm (i : Fin d) : (∫ ω, Z i ω ∂μ) = (Real.cos (Real.arccos (r i)) : ℂ) := by
    rw [hc i]; exact hMean i
  simpa only [hc] using profile_equality_iff_commonSignLaw μ hd Z
    (fun i => Real.arccos (r i)) hMeas hBound hθ hm hTotal

theorem CommonSignLaw.exponential
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {Z : Fin d → Ω → ℂ} {θ : Fin d → ℝ} (h : CommonSignLaw μ Z θ) :
    ∃ ε : Ω → ℝ, FairSign μ ε ∧ ∀ᵐ ω ∂μ, ∀ i : Fin d,
      Z i ω = Complex.exp (((ε ω * θ i : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨ε, hf, he⟩ := h
  refine ⟨ε, hf, ?_⟩
  filter_upwards [he, hf.2.1] with ω hω hsign
  intro i
  exact (hω i).trans (signedPhase_eq_exp (θ i) (ε ω) hsign)

theorem angles_eq_optimizer_of_profile_eq
    {d : ℕ} (hd : 3 ≤ d) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hEq : prescribedMeanProfile r = sharpScalarConstant d) :
    ∀ i, Real.arccos (r i) = ContinuousBranch.angle (d : ℝ) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  let θ : Fin d → ℝ := fun i => Real.arccos (r i)
  let S : ℝ := ∑ i : Fin d, θ i
  let α : ℝ := S / (d : ℝ)
  have hθ (i : Fin d) : 0 ≤ θ i ∧ θ i ≤ Real.pi / 2 :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (hr i).1⟩
  have hc (i : Fin d) : Real.cos (θ i) = r i :=
    Real.cos_arccos (by linarith [(hr i).1]) (hr i).2
  have hEndpoint : 1 + Real.cos (Real.pi / (d : ℝ)) ^ d < sharpScalarConstant d :=
    (ContinuousBranch.stability_scalar_inputs hd).2.2.2.2
  have hSπ : S < Real.pi := by
    by_contra hnot
    have hs : Real.pi ≤ ∑ i : Fin d, Real.arccos (r i) := le_of_not_gt hnot
    have hbound := prescribed_profile_saturated_equal_angle (by omega : 2 ≤ d) r hr hs
    rw [hEq] at hbound
    exact (not_lt_of_ge hbound) hEndpoint
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i hi => (hθ i).1)
  have hα : α ∈ Set.Icc 0 (Real.pi / (d : ℝ)) :=
    ⟨div_nonneg hS0 hdR.le, div_le_div_of_nonneg_right hSπ.le hdR.le⟩
  have hmul : (d : ℝ) * α = S := by dsimp [α]; field_simp
  have hUpper := prescribed_profile_unsaturated_equal_angle hd0 r hr hSπ.le
  have hObj : prescribedMeanProfile r ≤ ContinuousBranch.value (d : ℝ) α := by
    rw [ContinuousBranch.value_natCast]
    change prescribedMeanProfile r ≤ Real.cos α ^ d - Real.cos ((d : ℝ) * α)
    rw [hmul]
    exact hUpper
  have hMax := ContinuousBranch.value_le_constant hp hα
  have hC := ContinuousBranch.constant_natCast_of_three hd
  have hval : ContinuousBranch.value (d : ℝ) α = ContinuousBranch.constant (d : ℝ) := by
    rw [hEq] at hObj
    rw [hC]
    exact le_antisymm (hC ▸ hMax) hObj
  have hαeq := (ContinuousBranch.value_eq_constant_iff hp hα).mp hval
  have hProduct : (∏ i : Fin d, Real.cos (θ i)) = Real.cos α ^ d := by
    have hProfile := prescribedMeanProfile_unsaturated r hSπ.le
    have hV : ContinuousBranch.value (d : ℝ) α = Real.cos α ^ d - Real.cos S := by
      rw [ContinuousBranch.value_natCast]
      change Real.cos α ^ d - Real.cos ((d : ℝ) * α) = _
      rw [hmul]
    have hProdCast : (∏ i : Fin d, Real.cos (θ i)) = ∏ i : Fin d, r i := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hc i
    rw [hProdCast]
    rw [hV, hC] at hval
    change prescribedMeanProfile r = (∏ i : Fin d, r i) - Real.cos S at hProfile
    linarith
  have hEqual : ∀ i j, θ i = θ j :=
    (cosine_equal_angle_majorization_eq_iff hd0 θ hθ).mp hProduct
  intro i
  have hAll : θ = fun _ => θ i := funext (fun j => hEqual j i)
  have hAvg : α = θ i := by
    dsimp [α, S]
    rw [hAll]
    simp [Finset.sum_const, nsmul_eq_mul, hdR.ne']
  exact hAvg.symm.trans hαeq

theorem profile_eq_of_angles_eq_optimizer
    {d : ℕ} (hd : 3 ≤ d) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hAngles : ∀ i, Real.arccos (r i) = ContinuousBranch.angle (d : ℝ)) :
    prescribedMeanProfile r = sharpScalarConstant d := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let α := ContinuousBranch.angle (d : ℝ)
  have hSum : (∑ i : Fin d, Real.arccos (r i)) = (d : ℝ) * α := by
    simp_rw [hAngles]
    simp [α, Finset.sum_const, nsmul_eq_mul]
  have hTotal : (∑ i : Fin d, Real.arccos (r i)) < Real.pi := by
    rw [hSum]
    have hlt := (ContinuousBranch.angle_spec hp).1.2
    have hh := (lt_div_iff₀ hdR).mp hlt
    nlinarith only [hh]
  have hrEq (i : Fin d) : r i = Real.cos α := by
    have hc := Real.cos_arccos (by linarith [(hr i).1] : -1 ≤ r i) (hr i).2
    rw [hAngles i] at hc
    exact hc.symm
  rw [prescribedMeanProfile_unsaturated r hTotal.le, hSum]
  simp_rw [hrEq]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hV := ContinuousBranch.value_natCast d α
  have hC := ContinuousBranch.constant_natCast_of_three hd
  change ContinuousBranch.value (d : ℝ) α = sharpScalarConstant d at hC
  rw [hV] at hC
  exact hC

theorem profile_eq_sharp_iff_angles
    {d : ℕ} (hd : 3 ≤ d) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    prescribedMeanProfile r = sharpScalarConstant d ↔
      ∀ i, Real.arccos (r i) = ContinuousBranch.angle (d : ℝ) :=
  ⟨angles_eq_optimizer_of_profile_eq hd r hr,
    profile_eq_of_angles_eq_optimizer hd r hr⟩

theorem factorizationDefect_congr_ae
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
    (Z Y : Fin d → Ω → ℂ) (h : ∀ᵐ ω ∂μ, ∀ i, Z i ω = Y i ω) :
    factorizationDefect μ Z = factorizationDefect μ Y := by
  have hJoint : (∫ ω, ∏ i : Fin d, Z i ω ∂μ) = ∫ ω, ∏ i : Fin d, Y i ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with ω hω
    exact Finset.prod_congr rfl (fun i hi => hω i)
  have hMean (i : Fin d) : (∫ ω, Z i ω ∂μ) = ∫ ω, Y i ω ∂μ :=
    integral_congr_ae (h.mono (fun ω hω => hω i))
  simp only [factorizationDefect, hJoint, hMean]

theorem common_sign_marginal_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : ℝ) (ε : Ω → ℝ) (hf : FairSign μ ε) :
    (∫ ω, signedPhase θ (ε ω) ∂μ) = (Real.cos θ : ℂ) := by
  simpa using common_sign_joint_mean μ (fun _ : Fin 1 => θ) ε hf

theorem rotated_common_sign_defect_norm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (Z : Fin d → Ω → ℂ) (θ : Fin d → ℝ)
    (a : Fin d → ℂ) (ha : ∀ i, ‖a i‖ = 1) (ε : Ω → ℝ) (hf : FairSign μ ε)
    (hRep : ∀ᵐ ω ∂μ, ∀ i, Z i ω = a i * signedPhase (θ i) (ε ω)) :
    ‖factorizationDefect μ Z‖ =
      |Real.cos (∑ i : Fin d, θ i) - ∏ i : Fin d, Real.cos (θ i)| := by
  let Y : Fin d → Ω → ℂ := fun i ω => signedPhase (θ i) (ε ω)
  rw [factorizationDefect_congr_ae μ Z (fun i ω => a i * Y i ω) hRep,
    factorizationDefect_rotate_norm μ a Y ha]
  have hm (i : Fin d) : (∫ ω, Y i ω ∂μ) = (Real.cos (θ i) : ℂ) :=
    common_sign_marginal_mean μ (θ i) ε hf
  have hj : (∫ ω, ∏ i : Fin d, Y i ω ∂μ) = (Real.cos (∑ i : Fin d, θ i) : ℂ) :=
    common_sign_joint_mean μ θ ε hf
  have hc : (∏ i : Fin d, (Real.cos (θ i) : ℂ)) =
      ((∏ i : Fin d, Real.cos (θ i) : ℝ) : ℂ) := by norm_cast
  simp only [factorizationDefect, hm, hj, hc, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem CommonSignLaw.unrotate
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {Z : Fin d → Ω → ℂ} {θ : Fin d → ℝ}
    (h : CommonSignLaw μ (fun i ω => alignPhase (∫ u, Z i u ∂μ) * Z i ω) θ) :
    ∃ a : Fin d → ℂ, (∀ i, ‖a i‖ = 1) ∧ ∃ ε : Ω → ℝ,
      FairSign μ ε ∧ ∀ᵐ ω ∂μ, ∀ i, Z i ω = a i * signedPhase (θ i) (ε ω) := by
  obtain ⟨ε, hf, hRep⟩ := h
  refine ⟨fun i => star (alignPhase (∫ u, Z i u ∂μ)), ?_, ε, hf, ?_⟩
  · intro i; rw [norm_star, alignPhase_norm]
  · filter_upwards [hRep] with ω hω
    intro i
    have hinv := star_mul_of_unit _ (alignPhase_norm (∫ u, Z i u ∂μ))
    calc
      Z i ω = star (alignPhase (∫ u, Z i u ∂μ)) *
          (alignPhase (∫ u, Z i u ∂μ) * Z i ω) := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [hω i]

theorem rotated_prescribed_unequal_equality
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (hr : ∀ i, 0 < ‖∫ ω, Z i ω ∂μ‖ ∧ ‖∫ ω, Z i ω ∂μ‖ < 1)
    (hTotal : (∑ i : Fin d, Real.arccos ‖∫ ω, Z i ω ∂μ‖) < Real.pi) :
    ‖factorizationDefect μ Z‖ = prescribedMeanProfile (fun i => ‖∫ ω, Z i ω ∂μ‖) ↔
      ∃ a : Fin d → ℂ, (∀ i, ‖a i‖ = 1) ∧ ∃ ε : Ω → ℝ,
        FairSign μ ε ∧ ∀ᵐ ω ∂μ, ∀ i,
          Z i ω = a i * signedPhase (Real.arccos ‖∫ u, Z i u ∂μ‖) (ε ω) := by
  let r : Fin d → ℝ := fun i => ‖∫ ω, Z i ω ∂μ‖
  let Y : Fin d → Ω → ℂ := fun i ω => alignPhase (∫ u, Z i u ∂μ) * Z i ω
  have hYm (i : Fin d) : Measurable (Y i) := measurable_const.mul (hMeas i)
  have hYb (i : Fin d) : ∀ᵐ ω ∂μ, ‖Y i ω‖ ≤ 1 := by
    filter_upwards [hBound i] with ω hω
    simpa only [Y, norm_mul, alignPhase_norm, one_mul] using hω
  have hYn (i : Fin d) : (∫ ω, Y i ω ∂μ) = (r i : ℂ) := alignPhase_integral μ (Z i)
  have hCos (i : Fin d) : Real.cos (Real.arccos (r i)) = r i :=
    Real.cos_arccos (by linarith [(hr i).1]) (hr i).2.le
  constructor
  · intro he
    have hEq : ‖factorizationDefect μ Y‖ = (∏ i : Fin d, r i) -
        Real.cos (∑ i : Fin d, Real.arccos (r i)) := by
      rw [alignPhase_defect_norm μ Z, he, prescribedMeanProfile_unsaturated r hTotal.le]
    exact CommonSignLaw.unrotate ((prescribed_unequal_equality μ hd Y r hYm hYb hr hYn hTotal).mp hEq)
  · rintro ⟨a, ha, ε, hf, hRep⟩
    rw [rotated_common_sign_defect_norm μ Z (fun i => Real.arccos (r i)) a ha ε hf hRep]
    simp_rw [hCos]
    have hθ (i : Fin d) : 0 ≤ Real.arccos (r i) ∧ 0 ≤ Real.cos (Real.arccos (r i)) :=
      ⟨Real.arccos_nonneg _, by rw [hCos]; exact (hr i).1.le⟩
    have hge := finite_cos_product_ge_cos_sum Finset.univ (fun i => Real.arccos (r i))
      (fun i hi => (hθ i).1) (fun i hi => (hθ i).2) hTotal.le
    simp_rw [hCos] at hge
    rw [abs_of_nonpos (by linarith only [hge]), prescribedMeanProfile_unsaturated r hTotal.le]
    ring

theorem global_equality_iff_rotated_common_sign
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖factorizationDefect μ Z‖ = sharpScalarConstant d ↔
      ∃ a : Fin d → ℂ, (∀ i, ‖a i‖ = 1) ∧ ∃ ε : Ω → ℝ,
        FairSign μ ε ∧ ∀ᵐ ω ∂μ, ∀ i,
          Z i ω = a i * signedPhase (ContinuousBranch.angle (d : ℝ)) (ε ω) := by
  let r : Fin d → ℝ := fun i => ‖∫ ω, Z i ω ∂μ‖
  have hr (i : Fin d) : 0 ≤ r i ∧ r i ≤ 1 :=
    ⟨norm_nonneg _, complex_mean_norm_le_one μ (Z i)
      (unitDisk_integrable μ (Z i) (hMeas i) (hBound i)) (hBound i)⟩
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  let α := ContinuousBranch.angle (d : ℝ)
  constructor
  · intro he
    have hUpper := profile_global_prescribed_upper μ Z r hMeas hBound (fun i => rfl)
    have hProfile : prescribedMeanProfile r = sharpScalarConstant d :=
      le_antisymm (prescribed_profile_le_sharpScalarConstant (by omega) r hr) (he ▸ hUpper)
    have hAngles := angles_eq_optimizer_of_profile_eq hd r hr hProfile
    have hrEq (i : Fin d) : r i = Real.cos α := by
      have hc := Real.cos_arccos (by linarith [(hr i).1] : -1 ≤ r i) (hr i).2
      rw [hAngles i] at hc
      exact hc.symm
    have hrStrict (i : Fin d) : 0 < r i ∧ r i < 1 := by
      rw [hrEq i]
      exact ⟨Real.cos_pos_of_mem_Ioo
        ⟨by linarith [ContinuousBranch.angle_pos hp, Real.pi_pos], ContinuousBranch.angle_lt_half_pi hp⟩,
        by
          have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := α)
            (by norm_num) (by linarith [ContinuousBranch.angle_lt_half_pi hp, Real.pi_pos])
            (ContinuousBranch.angle_pos hp)
          simpa only [Real.cos_zero] using hlt⟩
    have hSum : (∑ i : Fin d, Real.arccos (r i)) = (d : ℝ) * α := by
      simp_rw [hAngles]
      simp [α, Finset.sum_const, nsmul_eq_mul]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hTotal : (∑ i : Fin d, Real.arccos (r i)) < Real.pi := by
      rw [hSum]
      have hh := (lt_div_iff₀ hdR).mp (ContinuousBranch.angle_spec hp).1.2
      nlinarith only [hh]
    have hEq : ‖factorizationDefect μ Z‖ = prescribedMeanProfile r := he.trans hProfile.symm
    obtain ⟨a, ha, ε, hf, hRep⟩ :=
      (rotated_prescribed_unequal_equality μ hd Z hMeas hBound hrStrict hTotal).mp hEq
    refine ⟨a, ha, ε, hf, ?_⟩
    filter_upwards [hRep] with ω hω
    intro i
    have hi : Real.arccos ‖∫ u, Z i u ∂μ‖ = ContinuousBranch.angle (d : ℝ) := hAngles i
    simpa only [hi] using hω i
  · rintro ⟨a, ha, ε, hf, hRep⟩
    rw [rotated_common_sign_defect_norm μ Z (fun _ => α) a ha ε hf hRep]
    simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hα0 := ContinuousBranch.angle_pos hp
    have hαhi := ContinuousBranch.angle_lt_half_pi hp
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hT : (∑ _i : Fin d, α) ≤ Real.pi := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hh := (lt_div_iff₀ hdR).mp (ContinuousBranch.angle_spec hp).1.2
      nlinarith only [hh]
    have hge := finite_cos_product_ge_cos_sum Finset.univ (fun _ : Fin d => α)
      (fun i hi => hα0.le)
      (fun i hi => (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα0, Real.pi_pos], hαhi⟩).le) hT
    simp only [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hge
    rw [abs_of_nonpos (by linarith only [hge])]
    have hC := ContinuousBranch.constant_natCast_of_three hd
    change ContinuousBranch.value (d : ℝ) α = sharpScalarConstant d at hC
    rw [ContinuousBranch.value_natCast] at hC
    change Real.cos α ^ d - Real.cos ((d : ℝ) * α) = _ at hC
    linarith only [hC]

theorem source_global_extremizers
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 3 ≤ d) (Z : Fin d → Ω → ℂ)
    (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖factorizationDefect μ Z‖ = sharpScalarConstant d ↔
      ∃ a : Fin d → ℂ, (∀ i, ‖a i‖ = 1) ∧ ∃ ε : Ω → ℝ,
        FairSign μ ε ∧ ∀ᵐ ω ∂μ, ∀ i,
          Z i ω = a i * Complex.exp
            (((ε ω * ContinuousBranch.angle (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [global_equality_iff_rotated_common_sign μ hd Z hMeas hBound]
  constructor <;> rintro ⟨a, ha, ε, hf, hRep⟩ <;> refine ⟨a, ha, ε, hf, ?_⟩
  · filter_upwards [hRep, hf.2.1] with ω hω hs
    intro i
    rw [hω i, signedPhase_eq_exp _ _ hs]
  · filter_upwards [hRep, hf.2.1] with ω hω hs
    intro i
    rw [hω i, signedPhase_eq_exp _ _ hs]

theorem ae_eq_mean_of_unit_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℂ) (hZ : Measurable Z) (hBound : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1)
    (hMean : ‖∫ ω, Z ω ∂μ‖ = 1) :
    ∀ᵐ ω ∂μ, Z ω = ∫ u, Z u ∂μ := by
  have hVar := unitDisk_centered_variance_le μ Z hZ hBound
  rw [hMean] at hVar
  have hNonneg : ∀ᵐ ω ∂μ, 0 ≤ ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2 :=
    Filter.Eventually.of_forall (fun ω => sq_nonneg _)
  have hI : Integrable (fun ω => ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2) μ :=
    (centered_memLp_two μ Z hZ hBound).norm.integrable_sq
  have hZero : (∫ ω, ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2 ∂μ) = 0 := by
    have hn := integral_nonneg_of_ae hNonneg
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hNonneg hI).mp hZero
  filter_upwards [hae] with ω hω
  have hn : ‖Z ω - ∫ u, Z u ∂μ‖ = 0 := by
    change ‖Z ω - ∫ u, Z u ∂μ‖ ^ 2 = 0 at hω
    nlinarith [norm_nonneg (Z ω - ∫ u, Z u ∂μ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem pair_global_equality_iff
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z W : Ω → ℂ) (hZ : Measurable Z) (hW : Measurable W)
    (hBZ : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1) (hBW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) :
    ‖pairDefect μ Z W‖ = 1 ↔
      (∫ ω, Z ω ∂μ) = 0 ∧ (∫ ω, W ω ∂μ) = 0 ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ᵐ ω ∂μ,
        ‖Z ω‖ = 1 ∧ ‖W ω‖ = 1 ∧ Z ω * W ω = γ := by
  constructor
  · intro he
    let m := ∫ ω, Z ω ∂μ
    let n := ∫ ω, W ω ∂μ
    have hm : ‖m‖ ≤ 1 := complex_mean_norm_le_one μ Z
      (unitDisk_integrable μ Z hZ hBZ) hBZ
    have hn : ‖n‖ ≤ 1 := complex_mean_norm_le_one μ W
      (unitDisk_integrable μ W hW hBW) hBW
    have hm0 : 0 ≤ 1 - ‖m‖ ^ 2 := by nlinarith [norm_nonneg m]
    have hn0 : 0 ≤ 1 - ‖n‖ ^ 2 := by nlinarith [norm_nonneg n]
    have hCov := complex_unitDisk_covariance_sq_le μ Z W hZ hW hBZ hBW
    rw [he] at hCov
    change (1 : ℝ) ^ 2 ≤ (1 - ‖m‖ ^ 2) * (1 - ‖n‖ ^ 2) at hCov
    have hA : (1 - ‖m‖ ^ 2) * (1 - ‖n‖ ^ 2) ≤ 1 - ‖m‖ ^ 2 := by
      nlinarith [mul_nonneg hm0 (sq_nonneg ‖n‖)]
    have hB : (1 - ‖m‖ ^ 2) * (1 - ‖n‖ ^ 2) ≤ 1 - ‖n‖ ^ 2 := by
      nlinarith [mul_nonneg hn0 (sq_nonneg ‖m‖)]
    have hmNorm : ‖m‖ = 0 := by nlinarith [norm_nonneg m]
    have hnNorm : ‖n‖ = 0 := by nlinarith [norm_nonneg n]
    have hmZero : m = 0 := norm_eq_zero.mp hmNorm
    have hnZero : n = 0 := norm_eq_zero.mp hnNorm
    let γ := ∫ ω, Z ω * W ω ∂μ
    have hγ : ‖γ‖ = 1 := by
      change ‖(∫ ω, Z ω * W ω ∂μ) - m * n‖ = 1 at he
      simpa only [hmZero, hnZero, zero_mul, sub_zero] using he
    have hBP : ∀ᵐ ω ∂μ, ‖Z ω * W ω‖ ≤ 1 := by
      filter_upwards [hBZ, hBW] with ω hz hw
      rw [norm_mul]
      nlinarith [norm_nonneg (Z ω), norm_nonneg (W ω)]
    have hAe := ae_eq_mean_of_unit_mean μ (fun ω => Z ω * W ω) (hZ.mul hW) hBP hγ
    refine ⟨hmZero, hnZero, γ, hγ, ?_⟩
    filter_upwards [hBZ, hBW, hAe] with ω hz hw hp
    have hprod : ‖Z ω‖ * ‖W ω‖ = 1 := by
      rw [← norm_mul, hp]
      exact hγ
    have hz1 : ‖Z ω‖ = 1 := by
      nlinarith [norm_nonneg (Z ω), norm_nonneg (W ω),
        mul_nonneg (norm_nonneg (Z ω)) (sub_nonneg.mpr hw)]
    have hw1 : ‖W ω‖ = 1 := by
      rw [hz1, one_mul] at hprod
      exact hprod
    exact ⟨hz1, hw1, hp⟩
  · rintro ⟨hm, hn, γ, hγ, hAe⟩
    have hJoint : (∫ ω, Z ω * W ω ∂μ) = γ := by
      calc
        (∫ ω, Z ω * W ω ∂μ) = ∫ _ω : Ω, γ ∂μ :=
          integral_congr_ae (hAe.mono (fun ω hω => hω.2.2))
        _ = γ := by simp
    simp only [pairDefect, hm, hn, zero_mul, sub_zero, hJoint, hγ]

theorem source_global_extremizers_two
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin 2 → Ω → ℂ) (hMeas : ∀ i, Measurable (Z i))
    (hBound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ‖factorizationDefect μ Z‖ = sharpScalarConstant 2 ↔
      (∫ ω, Z 0 ω ∂μ) = 0 ∧ (∫ ω, Z 1 ω ∂μ) = 0 ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ᵐ ω ∂μ,
        ‖Z 0 ω‖ = 1 ∧ ‖Z 1 ω‖ = 1 ∧ Z 0 ω * Z 1 ω = γ := by
  rw [ContinuousBranch.sharpScalarConstant_two_eq_one,
    factorizationDefect_two_eq_pairDefect]
  exact pair_global_equality_iff μ (Z 0) (Z 1) (hMeas 0) (hMeas 1) (hBound 0) (hBound 1)

end CF.P01.Equality
#print axioms CF.P01.Equality.affine_of_three_moments
#print axioms CF.P01.Equality.prescribed_unequal_equality
#print axioms CF.P01.Equality.rotated_prescribed_unequal_equality
#print axioms CF.P01.Equality.source_global_extremizers
#print axioms CF.P01.Equality.source_global_extremizers_two
