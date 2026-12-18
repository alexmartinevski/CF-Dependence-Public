import CF.P01.GammaDistanceDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P01 A15: the complex Gamma kernel and its angular distance

The path of bases stays in the open right half-plane. The exact norm and
real part identify the source's complex distance with its scalar angular
square. No restriction on the real exponent is needed for these identities.
-/

open Set Filter
open scoped Topology

namespace CF.P01.GammaDistance

theorem base_mem_slitPlane (t : ℝ) :
    (1 - (t : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  left
  simp

theorem base_ne_zero (t : ℝ) : 1 - (t : ℂ) * Complex.I ≠ 0 :=
  Complex.slitPlane_ne_zero (base_mem_slitPlane t)

/-- The principal argument is the continuous argument starting from zero. -/
theorem base_arg (t : ℝ) :
    Complex.arg (1 - (t : ℂ) * Complex.I) = -Real.arctan t := by
  have hr : 0 < (1 - (t : ℂ) * Complex.I).re := by simp
  have hb : Complex.arg (1 - (t : ℂ) * Complex.I) ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hr),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)⟩
  have ht : Real.tan (Complex.arg (1 - (t : ℂ) * Complex.I)) = -t := by
    simpa using Complex.tan_arg (1 - (t : ℂ) * Complex.I)
  simpa only [Real.arctan_neg] using (Real.arctan_eq_of_tan_eq ht hb).symm

theorem norm_base (t : ℝ) :
    ‖1 - (t : ℂ) * Complex.I‖ = Real.sqrt (1 + t ^ 2) := by
  simp [Complex.norm_eq_sqrt_sq_add_sq]

theorem kernel_continuous (α : ℝ) : Continuous (kernel α) := by
  have hb : Continuous (fun t : ℝ => (1 : ℂ) - (t : ℂ) * Complex.I) := by
    fun_prop
  exact hb.cpow continuous_const base_mem_slitPlane

theorem distance_continuous (α : ℝ) : Continuous (distance α) :=
  (continuous_const.sub (kernel_continuous α)).norm

@[simp] theorem kernel_zero (α : ℝ) : kernel α 0 = 1 := by
  simp [kernel]

@[simp] theorem distance_zero (α : ℝ) : distance α 0 = 0 := by
  simp [distance]

theorem distance_nonneg (α t : ℝ) : 0 ≤ distance α t := norm_nonneg _

theorem angleCoord_nonneg (t : ℝ) : 0 ≤ angleCoord t :=
  Real.arctan_nonneg.mpr (abs_nonneg t)

theorem angleCoord_lt_half_pi (t : ℝ) : angleCoord t < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

theorem angleCoord_mem_Ico (t : ℝ) : angleCoord t ∈ Ico 0 (Real.pi / 2) :=
  ⟨angleCoord_nonneg t, angleCoord_lt_half_pi t⟩

theorem cos_angleCoord_pos (t : ℝ) : 0 < Real.cos (angleCoord t) :=
  Real.cos_arctan_pos _

@[simp] theorem angleCoord_neg (t : ℝ) : angleCoord (-t) = angleCoord t := by
  simp [angleCoord]

theorem cos_angleCoord (t : ℝ) :
    Real.cos (angleCoord t) = ‖1 - (t : ℂ) * Complex.I‖⁻¹ := by
  simp [angleCoord, Real.cos_arctan, norm_base, one_div]

/-- The exact radial decay, valid for every real exponent. -/
theorem norm_kernel (α t : ℝ) :
    ‖kernel α t‖ = Real.cos (angleCoord t) ^ α := by
  rw [kernel, ← Complex.ofReal_neg, Complex.norm_cpow_real,
    Real.rpow_neg_eq_inv_rpow, ← cos_angleCoord]

theorem cos_mul_arctan_abs (α t : ℝ) :
    Real.cos (α * Real.arctan |t|) = Real.cos (α * Real.arctan t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, Real.arctan_neg, mul_neg, Real.cos_neg]

theorem re_kernel (α t : ℝ) :
    (kernel α t).re =
      Real.cos (angleCoord t) ^ α * Real.cos (α * angleCoord t) := by
  rw [kernel, ← Complex.ofReal_neg, Complex.cpow_ofReal_re,
    Real.rpow_neg_eq_inv_rpow, ← cos_angleCoord, base_arg]
  rw [show -Real.arctan t * -α = α * Real.arctan t by ring]
  rw [← cos_mul_arctan_abs]
  rfl

/-- The literal squared norm of the source kernel is the scalar angular objective. -/
theorem distance_sq_eq_angularSquare (α t : ℝ) :
    distance α t ^ 2 = angularSquare α (angleCoord t) := by
  have hn : ‖1 - kernel α t‖ ^ 2 =
      1 + ‖kernel α t‖ ^ 2 - 2 * (kernel α t).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  have hp : (Real.cos (angleCoord t) ^ α) ^ (2 : ℕ) =
      Real.cos (angleCoord t) ^ (2 * α) := by
    rw [mul_comm (2 : ℝ) α,
      Real.rpow_mul (cos_angleCoord_pos t).le, Real.rpow_two]
  change ‖1 - kernel α t‖ ^ 2 = _
  rw [hn, norm_kernel, re_kernel, hp]
  unfold angularSquare
  ring

@[simp] theorem distance_neg (α t : ℝ) : distance α (-t) = distance α t := by
  have h : distance α (-t) ^ 2 = distance α t ^ 2 := by
    rw [distance_sq_eq_angularSquare, distance_sq_eq_angularSquare, angleCoord_neg]
  nlinarith [distance_nonneg α (-t), distance_nonneg α t]

theorem norm_kernel_le_one {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    ‖kernel α t‖ ≤ 1 := by
  rw [norm_kernel]
  exact Real.rpow_le_one (cos_angleCoord_pos t).le (Real.cos_le_one _) hα

theorem distance_le_two {α : ℝ} (hα : 0 ≤ α) (t : ℝ) : distance α t ≤ 2 := by
  have h := norm_sub_le (1 : ℂ) (kernel α t)
  have hk := norm_kernel_le_one hα t
  simp only [norm_one] at h
  dsimp [distance]
  linarith

theorem bddAbove_range_distance {α : ℝ} (hα : 0 ≤ α) :
    BddAbove (Set.range (distance α)) := by
  refine ⟨2, ?_⟩
  rintro y ⟨t, rfl⟩
  exact distance_le_two hα t

/-- A general-filter angular limit, including either sign of an unbounded frequency. -/
theorem angleCoord_tendsto_half_pi {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto (fun i => |f i|) l atTop) :
    Tendsto (fun i => angleCoord (f i)) l (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hf

theorem kernel_tendsto_zero_of_abs_tendsto_atTop {α : ℝ} (hα : 0 < α)
    {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto (fun i => |f i|) l atTop) :
    Tendsto (fun i => kernel α (f i)) l (𝓝 0) := by
  have hc : Tendsto (fun i => Real.cos (angleCoord (f i))) l (𝓝 0) := by
    simpa only [Real.cos_pi_div_two, Function.comp_def] using
      Real.continuous_cos.continuousAt.tendsto.comp (angleCoord_tendsto_half_pi hf)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_kernel] using hc.rpow_const_nhds_zero hα

/-- The distance approaches one for arbitrary frequencies escaping in absolute value. -/
theorem distance_tendsto_one_of_abs_tendsto_atTop {α : ℝ} (hα : 0 < α)
    {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto (fun i => |f i|) l atTop) :
    Tendsto (fun i => distance α (f i)) l (𝓝 1) := by
  have hk := kernel_tendsto_zero_of_abs_tendsto_atTop hα hf
  have h1 : Tendsto (fun _ : ι => (1 : ℂ)) l (𝓝 1) := tendsto_const_nhds
  simpa only [distance, sub_zero, norm_one] using
    (h1.sub hk).norm

theorem distance_tendsto_one_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (distance α) atTop (𝓝 1) :=
  distance_tendsto_one_of_abs_tendsto_atTop hα tendsto_abs_atTop_atTop

end CF.P01.GammaDistance
