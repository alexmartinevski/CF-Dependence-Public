import CF.P01.SineComparison
import CF.P01.LogEntropySharp
import CF.P01.StrictDimensionGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# P01 A5: complete real-parameter scalar branch

The four layers below form one compilation unit so all source obligations are
checked together. They were not previously accepted modules. Old A4 sources,
statements, tools, toolchain and audit policy remain unchanged.
-/

/-!
# P01 A5: real-parameter stationarity and its unique interior root

All powers in this module have real exponents. The original formula is used
literally; no substitute objective or uniqueness assumption is introduced.
-/

namespace CF.P01.ContinuousBranch

noncomputable def value (p t : ℝ) : ℝ := Real.cos t ^ p - Real.cos (p * t)
noncomputable def denominator (p t : ℝ) : ℝ := Real.sin t * Real.cos t ^ (p - 1)
noncomputable def equation (p t : ℝ) : ℝ := Real.sin (p * t) - denominator p t
noncomputable def ratio (p t : ℝ) : ℝ := Real.sin (p * t) / denominator p t

/-- The full scalar interval lies strictly before pi/2 when p>2. -/
theorem upper_lt_half_pi {p : ℝ} (hp : 2 < p) : Real.pi / p < Real.pi / 2 := by
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hp

theorem cos_pos_on_domain {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Icc 0 (Real.pi / p)) : 0 < Real.cos t := by
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 (upper_lt_half_pi hp)⟩

theorem sin_pos_on_interior {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Ioo 0 (Real.pi / p)) : 0 < Real.sin t := by
  exact Real.sin_pos_of_pos_of_lt_pi ht.1
    (by linarith [upper_lt_half_pi hp, ht.2, Real.pi_pos])

theorem cos_lt_one_on_interior {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Ioo 0 (Real.pi / p)) : Real.cos t < 1 := by
  simpa only [Real.cos_zero] using
    Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := t) (by norm_num)
      (by linarith [upper_lt_half_pi hp, ht.2, Real.pi_pos]) ht.1

theorem denominator_pos {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Ioo 0 (Real.pi / p)) : 0 < denominator p t := by
  exact mul_pos (sin_pos_on_interior hp ht)
    (Real.rpow_pos_of_pos (cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩) _)

/-- Exact first angular derivative of the original objective. -/
theorem hasDerivAt_value (p t : ℝ) (hc : 0 < Real.cos t) :
    HasDerivAt (value p) (p * equation p t) t := by
  have h := ((Real.hasDerivAt_cos t).rpow_const
    (p := p) (Or.inl hc.ne')).sub (((hasDerivAt_id t).const_mul p).cos)
  change HasDerivAt (value p) _ t at h
  apply h.congr_deriv
  dsimp [value, equation, denominator]
  ring

/-- Exact angular derivative of the positive stationarity denominator. -/
theorem hasDerivAt_denominator (p t : ℝ) (hc : 0 < Real.cos t) :
    HasDerivAt (denominator p)
      (Real.cos t * Real.cos t ^ (p - 1) -
        (p - 1) * Real.sin t ^ 2 * Real.cos t ^ (p - 2)) t := by
  have h := (Real.hasDerivAt_sin t).mul
    ((Real.hasDerivAt_cos t).rpow_const (p := p - 1) (Or.inl hc.ne'))
  have he : p - 1 - 1 = p - 2 := by ring
  simp only [he] at h
  change HasDerivAt (denominator p) _ t at h
  apply h.congr_deriv
  ring

theorem hasDerivAt_equation (p t : ℝ) (hc : 0 < Real.cos t) :
    HasDerivAt (equation p)
      (p * Real.cos (p * t) - Real.cos t * Real.cos t ^ (p - 1) +
        (p - 1) * Real.sin t ^ 2 * Real.cos t ^ (p - 2)) t := by
  have h := (((hasDerivAt_id t).const_mul p).sin).sub (hasDerivAt_denominator p t hc)
  change HasDerivAt (equation p) _ t at h
  apply h.congr_deriv
  dsimp [equation]
  ring

/-- Exact ratio derivative. The sine kernel replaces the old cosine-sign split. -/
theorem hasDerivAt_ratio (p t : ℝ) (hs : 0 < Real.sin t) (hc : 0 < Real.cos t) :
    HasDerivAt (ratio p)
      (CF.P01.sineWronskian (p - 1) 1 t /
        (Real.sin t ^ 2 * Real.cos t ^ p)) t := by
  have hd : denominator p t ≠ 0 :=
    (mul_pos hs (Real.rpow_pos_of_pos hc (p - 1))).ne'
  have h := (((hasDerivAt_id t).const_mul p).sin).div
    (hasDerivAt_denominator p t hc) hd
  have h1 : Real.cos t ^ (p - 1) = Real.cos t ^ p / Real.cos t := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  have h2 : Real.cos t ^ (p - 2) = Real.cos t ^ p / Real.cos t ^ 2 := by
    rw [Real.rpow_sub hc, Real.rpow_two]
  have hsadd : Real.sin (p * t) =
      Real.sin ((p - 1) * t) * Real.cos t +
        Real.cos ((p - 1) * t) * Real.sin t := by
    rw [show p * t = (p - 1) * t + t by ring, Real.sin_add]
  have hcadd : Real.cos (p * t) =
      Real.cos ((p - 1) * t) * Real.cos t -
        Real.sin ((p - 1) * t) * Real.sin t := by
    rw [show p * t = (p - 1) * t + t by ring, Real.cos_add]
  have htrig :
      p * Real.cos (p * t) * Real.sin t * Real.cos t -
        Real.sin (p * t) * (Real.cos t ^ 2 - (p - 1) * Real.sin t ^ 2) =
      CF.P01.sineWronskian (p - 1) 1 t := by
    rw [hsadd, hcadd]
    unfold CF.P01.sineWronskian
    simp only [one_mul, mul_one]
    calc
      _ = ((p - 1) * (Real.sin t * Real.cos ((p - 1) * t)) -
          Real.cos t * Real.sin ((p - 1) * t)) *
          (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  have hpow : Real.cos t ^ p ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
  change HasDerivAt (fun u => Real.sin (p * u) / denominator p u) _ t
  apply h.congr_deriv
  dsimp [denominator]
  rw [h1, h2, ← htrig]
  field_simp [hs.ne', hc.ne', hpow]
  <;> ring

/-- Strictly negative derivative throughout the source interval. -/
theorem ratio_deriv_neg {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Ioo 0 (Real.pi / p)) : deriv (ratio p) t < 0 := by
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  have hs := sin_pos_on_interior hp ht
  rw [(hasDerivAt_ratio p t hs hc).deriv]
  have hpp : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpi : Real.pi / p < Real.pi / (p - 1) :=
    div_lt_div_of_pos_left Real.pi_pos hp1 (by linarith)
  exact div_neg_of_neg_of_pos
    (CF.P01.sineWronskian_neg (by norm_num) (by linarith) ht.1 (lt_trans ht.2 hpi))
    (mul_pos (sq_pos_of_pos hs) (Real.rpow_pos_of_pos hc p))

theorem strictAntiOn_ratio {p : ℝ} (hp : 2 < p) :
    StrictAntiOn (ratio p) (Set.Ioo 0 (Real.pi / p)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) (Real.pi / p))
  · intro t ht
    exact (hasDerivAt_ratio p t (sin_pos_on_interior hp ht)
      (cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩)).continuousAt.continuousWithinAt
  · intro t ht
    exact ratio_deriv_neg hp (by simpa using ht)

theorem equation_zero_iff_ratio_one {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Set.Ioo 0 (Real.pi / p)) : equation p t = 0 ↔ ratio p t = 1 := by
  unfold equation ratio
  rw [sub_eq_zero, div_eq_one_iff_eq (denominator_pos hp ht).ne']

theorem lower_pos {p : ℝ} (hp : 2 < p) : 0 < Real.pi / (p + 1) :=
  div_pos Real.pi_pos (by linarith)

theorem lower_lt_upper {p : ℝ} (hp : 2 < p) : Real.pi / (p + 1) < Real.pi / p :=
  div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)

/-- A strict positive value at the precise source lower bound. -/
theorem equation_lower_pos {p : ℝ} (hp : 2 < p) :
    0 < equation p (Real.pi / (p + 1)) := by
  let t := Real.pi / (p + 1)
  have ht : t ∈ Set.Ioo 0 (Real.pi / p) := ⟨lower_pos hp, lower_lt_upper hp⟩
  have hs := sin_pos_on_interior hp ht
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  have hcl := cos_lt_one_on_interior hp ht
  have hpow : Real.cos t ^ (p - 1) < 1 := Real.rpow_lt_one hc.le hcl (by linarith)
  have hpt : p * t = Real.pi - t := by
    dsimp [t]
    field_simp [show p + 1 ≠ 0 by linarith]
    <;> ring
  have he : Real.sin (p * t) = Real.sin t := by rw [hpt, Real.sin_pi_sub]
  change 0 < Real.sin (p * t) - Real.sin t * Real.cos t ^ (p - 1)
  rw [he]
  nlinarith [mul_lt_mul_of_pos_left hpow hs]

/-- A strict negative value at the upper endpoint. -/
theorem equation_upper_neg {p : ℝ} (hp : 2 < p) :
    equation p (Real.pi / p) < 0 := by
  have hp0 : 0 < p := by linarith
  have ht : 0 < Real.pi / p := div_pos Real.pi_pos hp0
  have hc := cos_pos_on_domain hp ⟨ht.le, le_rfl⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi ht
    (by linarith [upper_lt_half_pi hp, Real.pi_pos])
  have he : p * (Real.pi / p) = Real.pi := by field_simp [hp0.ne']
  unfold equation denominator
  rw [he, Real.sin_pi, zero_sub]
  exact neg_neg_of_pos (mul_pos hs (Real.rpow_pos_of_pos hc _))

/-- Existence with the strict lower source bound, proved directly by IVT. -/
theorem exists_stationary_localized {p : ℝ} (hp : 2 < p) :
    ∃ t ∈ Set.Ioo (Real.pi / (p + 1)) (Real.pi / p), equation p t = 0 := by
  have hc : ContinuousOn (equation p) (Set.Icc (Real.pi / (p + 1)) (Real.pi / p)) := by
    intro t ht
    exact (hasDerivAt_equation p t
      (cos_pos_on_domain hp ⟨le_trans (lower_pos hp).le ht.1, ht.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (lower_lt_upper hp).le hc
    (show (0 : ℝ) ∈ Set.Icc (equation p (Real.pi / p))
      (equation p (Real.pi / (p + 1))) from ⟨(equation_upper_neg hp).le, (equation_lower_pos hp).le⟩)
  have hl : Real.pi / (p + 1) < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro h
    have hh := equation_lower_pos hp
    rw [h, he] at hh
    exact lt_irrefl _ hh
  have hu : t < Real.pi / p := by
    refine lt_of_le_of_ne ht.2 ?_
    intro h
    have hh := equation_upper_neg hp
    rw [← h, he] at hh
    exact lt_irrefl _ hh
  exact ⟨t, ⟨hl, hu⟩, he⟩

/-- A unique stationary root in the entire open source interval. -/
theorem exists_unique_stationary {p : ℝ} (hp : 2 < p) :
    ∃! t, t ∈ Set.Ioo 0 (Real.pi / p) ∧ equation p t = 0 := by
  obtain ⟨t, ht, he⟩ := exists_stationary_localized hp
  have ht' : t ∈ Set.Ioo 0 (Real.pi / p) := ⟨lt_trans (lower_pos hp) ht.1, ht.2⟩
  refine ⟨t, ⟨ht', he⟩, ?_⟩
  intro u hu
  apply (strictAntiOn_ratio hp).injOn hu.1 ht'
  exact (equation_zero_iff_ratio_one hp hu.1).mp hu.2 |>.trans
    ((equation_zero_iff_ratio_one hp ht').mp he).symm

end CF.P01.ContinuousBranch

/-!
# P01 A5: the global optimizer, exact curvature and source localization

No existence, uniqueness or nondegeneracy is assumed. All are derived
from the literal source objective and the signed sine kernel.
-/

open Set Filter
open scoped Topology

namespace CF.P01.ContinuousBranch

noncomputable def angle (p : ℝ) : ℝ :=
  if hp : 2 < p then (exists_unique_stationary hp).exists.choose else Real.pi / 2

noncomputable def constant (p : ℝ) : ℝ := value p (angle p)
noncomputable def delta (p : ℝ) : ℝ := Real.pi - p * angle p

theorem angle_spec {p : ℝ} (hp : 2 < p) :
    angle p ∈ Ioo 0 (Real.pi / p) ∧ equation p (angle p) = 0 := by
  simpa only [angle, dif_pos hp] using (exists_unique_stationary hp).exists.choose_spec

theorem eq_angle_of_stationary {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Ioo 0 (Real.pi / p)) (he : equation p t = 0) : t = angle p :=
  (exists_unique_stationary hp).unique ⟨ht, he⟩ (angle_spec hp)

theorem angle_localized {p : ℝ} (hp : 2 < p) :
    angle p ∈ Ioo (Real.pi / (p + 1)) (Real.pi / p) := by
  obtain ⟨t, ht, he⟩ := exists_stationary_localized hp
  have heq := eq_angle_of_stationary hp ⟨lt_trans (lower_pos hp) ht.1, ht.2⟩ he
  simpa only [heq] using ht

theorem angle_pos {p : ℝ} (hp : 2 < p) : 0 < angle p := (angle_spec hp).1.1

theorem angle_lt_half_pi {p : ℝ} (hp : 2 < p) : angle p < Real.pi / 2 :=
  lt_trans (angle_spec hp).1.2 (upper_lt_half_pi hp)

theorem ratio_angle {p : ℝ} (hp : 2 < p) : ratio p (angle p) = 1 :=
  (equation_zero_iff_ratio_one hp (angle_spec hp).1).mp (angle_spec hp).2

/-- The exact source stationary equation. -/
theorem stationary_angle {p : ℝ} (hp : 2 < p) :
    Real.sin (p * angle p) = Real.sin (angle p) * Real.cos (angle p) ^ (p - 1) := by
  simpa only [equation, denominator, sub_eq_zero] using (angle_spec hp).2

/-- Positive derivative before the unique stationary point. -/
theorem equation_pos_before {p t : ℝ} (hp : 2 < p) (ht : 0 < t)
    (hta : t < angle p) : 0 < equation p t := by
  have hti : t ∈ Ioo 0 (Real.pi / p) := ⟨ht, lt_trans hta (angle_spec hp).1.2⟩
  have hq := strictAntiOn_ratio hp hti (angle_spec hp).1 hta
  rw [ratio_angle hp] at hq
  have h := (lt_div_iff₀ (denominator_pos hp hti)).mp hq
  simpa only [one_mul, equation, sub_pos] using h

/-- Negative derivative after the unique stationary point. -/
theorem equation_neg_after {p t : ℝ} (hp : 2 < p) (hat : angle p < t)
    (ht : t < Real.pi / p) : equation p t < 0 := by
  have hti : t ∈ Ioo 0 (Real.pi / p) := ⟨lt_trans (angle_pos hp) hat, ht⟩
  have hq := strictAntiOn_ratio hp (angle_spec hp).1 hti hat
  rw [ratio_angle hp] at hq
  have h := (div_lt_iff₀ (denominator_pos hp hti)).mp hq
  simpa only [one_mul, equation, sub_neg] using h

theorem continuousOn_value {p : ℝ} (hp : 2 < p) :
    ContinuousOn (value p) (Icc 0 (Real.pi / p)) := by
  intro t ht
  exact (hasDerivAt_value p t (cos_pos_on_domain hp ht)).continuousAt.continuousWithinAt

theorem strictMonoOn_value_before {p : ℝ} (hp : 2 < p) :
    StrictMonoOn (value p) (Icc 0 (angle p)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (angle p))
  · exact (continuousOn_value hp).mono
      (fun _ ht => ⟨ht.1, le_trans ht.2 (angle_spec hp).1.2.le⟩)
  · intro t ht
    have ht' : t ∈ Ioo 0 (angle p) := by simpa only [interior_Icc] using ht
    rw [(hasDerivAt_value p t
      (cos_pos_on_domain hp ⟨ht'.1.le, (lt_trans ht'.2 (angle_spec hp).1.2).le⟩)).deriv]
    exact mul_pos (by linarith) (equation_pos_before hp ht'.1 ht'.2)

theorem strictAntiOn_value_after {p : ℝ} (hp : 2 < p) :
    StrictAntiOn (value p) (Icc (angle p) (Real.pi / p)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (angle p) (Real.pi / p))
  · exact (continuousOn_value hp).mono
      (fun _ ht => ⟨le_trans (angle_pos hp).le ht.1, ht.2⟩)
  · intro t ht
    have ht' : t ∈ Ioo (angle p) (Real.pi / p) := by simpa only [interior_Icc] using ht
    rw [(hasDerivAt_value p t
      (cos_pos_on_domain hp ⟨(lt_trans (angle_pos hp) ht'.1).le, ht'.2.le⟩)).deriv]
    exact mul_neg_of_pos_of_neg (by linarith) (equation_neg_after hp ht'.1 ht'.2)

/-- Strict global maximality includes both endpoints. -/
theorem value_lt_constant_of_ne {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc 0 (Real.pi / p)) (hne : t ≠ angle p) : value p t < constant p := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_value_before hp ⟨ht.1, hlt.le⟩ ⟨(angle_pos hp).le, le_rfl⟩ hlt
  · exact strictAntiOn_value_after hp ⟨le_rfl, (angle_spec hp).1.2.le⟩ ⟨hgt.le, ht.2⟩ hgt

theorem value_le_constant {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc 0 (Real.pi / p)) : value p t ≤ constant p := by
  by_cases he : t = angle p
  · simp only [he, constant, le_refl]
  · exact (value_lt_constant_of_ne hp ht he).le

theorem value_eq_constant_iff {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc 0 (Real.pi / p)) : value p t = constant p ↔ t = angle p := by
  constructor
  · intro he
    by_contra hn
    exact (value_lt_constant_of_ne hp ht hn).ne he
  · intro he
    simp only [he, constant]

/-- The kernel identity needed for exact curvature, not merely its sign. -/
theorem stationarity_wronskian_identity (p t : ℝ) :
    p * Real.cos (p * t) * Real.sin t * Real.cos t -
      Real.sin (p * t) * (Real.cos t ^ 2 - (p - 1) * Real.sin t ^ 2) =
    CF.P01.sineWronskian (p - 1) 1 t := by
  have harg : p * t = (p - 1) * t + t := by ring
  rw [harg, Real.cos_add, Real.sin_add]
  unfold CF.P01.sineWronskian
  simp only [one_mul, mul_one]
  calc
    _ = ((p - 1) * (Real.sin t * Real.cos ((p - 1) * t)) -
        Real.cos t * Real.sin ((p - 1) * t)) *
        (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

/-- Exact root derivative, useful independently of the selected optimizer. -/
theorem hasDerivAt_equation_at_root {p t : ℝ} (hs : 0 < Real.sin t)
    (hc : 0 < Real.cos t) (he : equation p t = 0) :
    HasDerivAt (equation p)
      (CF.P01.sineWronskian (p - 1) 1 t / (Real.sin t * Real.cos t)) t := by
  have hz : Real.sin (p * t) = Real.sin t * Real.cos t ^ (p - 1) := by
    simpa only [equation, denominator, sub_eq_zero] using he
  have h1 : Real.cos t ^ (p - 1) = Real.cos t ^ p / Real.cos t := by
    rw [Real.rpow_sub hc, Real.rpow_one]
  have h2 : Real.cos t ^ (p - 2) = Real.cos t ^ p / Real.cos t ^ 2 := by
    rw [Real.rpow_sub hc, Real.rpow_two]
  apply (hasDerivAt_equation p t hc).congr_deriv
  apply (eq_div_iff (mul_ne_zero hs.ne' hc.ne')).mpr
  rw [← stationarity_wronskian_identity, hz, h1, h2]
  field_simp [hc.ne']
  <;> ring

/-- Exact second derivative of F at every interior stationary point. -/
theorem hasDerivAt_value_deriv_at_root {p t : ℝ} (hs : 0 < Real.sin t)
    (hc : 0 < Real.cos t) (he : equation p t = 0) :
    HasDerivAt (deriv (value p))
      (p * CF.P01.sineWronskian (p - 1) 1 t / (Real.sin t * Real.cos t)) t := by
  have hnear : ∀ᶠ u in 𝓝 t, 0 < Real.cos u :=
    Real.continuous_cos.continuousAt.eventually (Ioi_mem_nhds hc)
  have hev : deriv (value p) =ᶠ[𝓝 t] (fun u => p * equation p u) := by
    filter_upwards [hnear] with u hu
    exact (hasDerivAt_value p u hu).deriv
  have h := ((hasDerivAt_equation_at_root hs hc he).const_mul p).congr_of_eventuallyEq hev
  apply h.congr_deriv
  ring

/-- Strict negative second derivative; no nondegeneracy assumption. -/
theorem second_deriv_angle_neg {p : ℝ} (hp : 2 < p) :
    deriv (deriv (value p)) (angle p) < 0 := by
  have ht := (angle_spec hp).1
  have hs := sin_pos_on_interior hp ht
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  rw [(hasDerivAt_value_deriv_at_root hs hc (angle_spec hp).2).deriv]
  have hpi : Real.pi / p < Real.pi / (p - 1) :=
    div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
  have hw := CF.P01.sineWronskian_neg (a := p - 1) (b := 1)
    (by norm_num) (by linarith) ht.1 (lt_trans ht.2 hpi)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hw) (mul_pos hs hc)

theorem equation_deriv_angle_neg {p : ℝ} (hp : 2 < p) :
    deriv (equation p) (angle p) < 0 := by
  have ht := (angle_spec hp).1
  have hs := sin_pos_on_interior hp ht
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  rw [(hasDerivAt_equation_at_root hs hc (angle_spec hp).2).deriv]
  have hpi : Real.pi / p < Real.pi / (p - 1) :=
    div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
  exact div_neg_of_neg_of_pos
    (CF.P01.sineWronskian_neg (by norm_num) (by linarith) ht.1 (lt_trans ht.2 hpi))
    (mul_pos hs hc)

theorem delta_pos {p : ℝ} (hp : 2 < p) : 0 < delta p := by
  have h := (lt_div_iff₀ (show 0 < p by linarith)).mp (angle_spec hp).1.2
  dsimp [delta]
  nlinarith

theorem delta_lt_angle {p : ℝ} (hp : 2 < p) : delta p < angle p := by
  have h := (div_lt_iff₀ (show 0 < p + 1 by linarith)).mp (angle_localized hp).1
  dsimp [delta]
  nlinarith

theorem sin_delta {p : ℝ} (hp : 2 < p) :
    Real.sin (delta p) = Real.sin (angle p) * Real.cos (angle p) ^ (p - 1) := by
  rw [delta, Real.sin_pi_sub]
  exact stationary_angle hp

/-- The phase deficit has sine strictly below one half. -/
theorem sin_delta_lt_half {p : ℝ} (hp : 2 < p) : Real.sin (delta p) < 1 / 2 := by
  have ht := (angle_spec hp).1
  have hs := sin_pos_on_interior hp ht
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  have hcl := cos_lt_one_on_interior hp ht
  have hpow : Real.cos (angle p) ^ (p - 1) < Real.cos (angle p) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt hc hcl (show (1 : ℝ) < p - 1 by linarith)
  rw [sin_delta hp]
  have hm := mul_lt_mul_of_pos_left hpow hs
  nlinarith [Real.sin_sq_add_cos_sq (angle p), sq_nonneg (Real.sin (angle p) - Real.cos (angle p))]

theorem delta_lt_sixth_pi {p : ℝ} (hp : 2 < p) : delta p < Real.pi / 6 := by
  have hdhalf : delta p < Real.pi / 2 := lt_trans (delta_lt_angle hp) (angle_lt_half_pi hp)
  by_contra hn
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi / 6 by linarith [Real.pi_pos]) hdhalf.le (le_of_not_gt hn)
  rw [Real.sin_pi_div_six] at hm
  exact (not_lt_of_ge hm) (sin_delta_lt_half hp)

theorem delta_lt_complement {p : ℝ} (hp : 2 < p) : delta p < Real.pi / 2 - angle p := by
  have ht := (angle_spec hp).1
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  have hcl := cos_lt_one_on_interior hp ht
  have hpow : Real.cos (angle p) ^ (p - 1) < Real.cos (angle p) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt hc hcl (show (1 : ℝ) < p - 1 by linarith)
  have hsin : Real.sin (delta p) < Real.cos (angle p) := by
    rw [sin_delta hp]
    calc
      _ ≤ Real.cos (angle p) ^ (p - 1) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Real.sin_le_one (angle p)) (Real.rpow_pos_of_pos hc (p - 1)).le
      _ < _ := hpow
  by_contra hn
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi / 2 - angle p by linarith [angle_lt_half_pi hp, Real.pi_pos])
    (lt_trans (delta_lt_angle hp) (angle_lt_half_pi hp)).le (le_of_not_gt hn)
  rw [Real.sin_pi_div_two_sub] at hm
  exact (not_lt_of_ge hm) hsin

/-- All three strict source deficit bounds, with no numerical constants added. -/
theorem delta_bounds {p : ℝ} (hp : 2 < p) :
    0 < delta p ∧ delta p < min (angle p) (min (Real.pi / 6) (Real.pi / 2 - angle p)) := by
  exact ⟨delta_pos hp, lt_min (delta_lt_angle hp)
    (lt_min (delta_lt_sixth_pi hp) (delta_lt_complement hp))⟩

end CF.P01.ContinuousBranch

/-!
# P01 A5: analytic dependence and exact parameter derivatives

The analytic implicit-function theorem is used with order omega, not infinity.
The locally constructed branch is identified with the already proved unique
source maximizer. No implicit-function conclusion is assumed.
-/

open Set Filter
open scoped Topology ContDiff

namespace CF.P01.ContinuousBranch

noncomputable def parameterSlope (p t : ℝ) : ℝ :=
  t * Real.cos (p * t) - Real.sin t * Real.cos t ^ (p - 1) * Real.log (Real.cos t)

/-- Joint real analyticity of the literal stationary equation wherever cos(t)>0. -/
theorem contDiffAt_equation_joint (p t : ℝ) (hc : 0 < Real.cos t) :
    ContDiffAt ℝ ω (fun z : ℝ × ℝ => equation z.1 z.2) (p, t) := by
  unfold equation denominator
  exact ((contDiffAt_fst.mul contDiffAt_snd).sin).sub
    (contDiffAt_snd.sin.mul
      (contDiffAt_snd.cos.rpow (contDiffAt_fst.sub contDiffAt_const) hc.ne'))

/-- The nonzero angular derivative makes the implicit partial map invertible. -/
theorem angular_partial_invertible {p : ℝ} (hp : 2 < p) :
    (fderiv ℝ (fun z : ℝ × ℝ => equation z.1 z.2) (p, angle p) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let f : ℝ × ℝ → ℝ := fun z => equation z.1 z.2
  let r : ℝ := deriv (equation p) (angle p)
  have hr : r ≠ 0 := (equation_deriv_angle_neg hp).ne
  have hc := cos_pos_on_domain hp ⟨(angle_pos hp).le, (angle_spec hp).1.2.le⟩
  have hf := contDiffAt_equation_joint p (angle p) hc
  have hsec : HasFDerivAt (fun t : ℝ => (p, t))
      (ContinuousLinearMap.inr ℝ ℝ ℝ) (angle p) := by
    convert (hasFDerivAt_const p (angle p)).prodMk (hasFDerivAt_id (angle p)) using 1 <;>
      ext x <;> simp
  have hcomp := (hf.differentiableAt (by simp)).hasFDerivAt.comp (angle p) hsec
  have hscalar : HasFDerivAt (equation p) (r • ContinuousLinearMap.id ℝ ℝ) (angle p) := by
    have h := (hasDerivAt_equation p (angle p) hc).differentiableAt.hasDerivAt.hasFDerivAt
    convert h using 1 <;> ext x <;> simp [r, smul_eq_mul] <;> ring
  have heq : fderiv ℝ f (p, angle p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      r • ContinuousLinearMap.id ℝ ℝ := hcomp.unique hscalar
  change (fderiv ℝ f (p, angle p) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible
  rw [heq]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := r⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · ext x
    simp [smul_eq_mul, mul_assoc, hr]
  · ext x
    simp [smul_eq_mul, mul_assoc, hr]

/-- Real analytic dependence of the unique global optimizer on every p>2. -/
theorem contDiffAt_angle {p : ℝ} (hp : 2 < p) : ContDiffAt ℝ ω angle p := by
  let f : ℝ × ℝ → ℝ := fun z => equation z.1 z.2
  have hc := cos_pos_on_domain hp ⟨(angle_pos hp).le, (angle_spec hp).1.2.le⟩
  have hf : ContDiffAt ℝ ω f (p, angle p) := contDiffAt_equation_joint p (angle p) hc
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := angular_partial_invertible hp
  let ψ : ℝ → ℝ := hf.implicitFunction hn hi
  have hself : ψ p = angle p := hf.implicitFunction_apply_self hn hi
  have hreg : ContDiffAt ℝ ω ψ p := hf.contDiffAt_implicitFunction hn hi
  have hpos : ∀ᶠ q in 𝓝 p, 0 < ψ q :=
    hreg.continuousAt.eventually (Ioi_mem_nhds (by rw [hself]; exact angle_pos hp))
  have hupper : ∀ᶠ q in 𝓝 p, ψ q < Real.pi / q := by
    have hcont : ContinuousAt (fun q : ℝ => Real.pi / q - ψ q) p :=
      (continuousAt_const.div continuousAt_id (show p ≠ 0 by linarith)).sub hreg.continuousAt
    have h0 : 0 < Real.pi / p - ψ p := by rw [hself]; exact sub_pos.mpr (angle_spec hp).1.2
    filter_upwards [hcont.eventually (Ioi_mem_nhds h0)] with q hq
    exact sub_pos.mp hq
  have hroot := hf.eventually_apply_implicitFunction hn hi
  have heq : angle =ᶠ[𝓝 p] ψ := by
    filter_upwards [Ioi_mem_nhds hp, hpos, hupper, hroot] with q hq hqp hqu hqe
    have hz : equation q (ψ q) = 0 := hqe.trans (angle_spec hp).2
    exact (eq_angle_of_stationary hq ⟨hqp, hqu⟩ hz).symm
  exact hreg.congr_of_eventuallyEq heq

theorem analyticAt_angle {p : ℝ} (hp : 2 < p) : AnalyticAt ℝ angle p :=
  (contDiffAt_angle hp).analyticAt

theorem contDiffAt_constant {p : ℝ} (hp : 2 < p) : ContDiffAt ℝ ω constant p := by
  have ha := contDiffAt_angle hp
  have hc := cos_pos_on_domain hp ⟨(angle_pos hp).le, (angle_spec hp).1.2.le⟩
  unfold constant value
  exact (ha.cos.rpow contDiffAt_id hc.ne').sub (contDiffAt_id.mul ha).cos

theorem analyticAt_constant {p : ℝ} (hp : 2 < p) : AnalyticAt ℝ constant p :=
  (contDiffAt_constant hp).analyticAt

/-- Exact partial parameter derivative, before specializing to a root. -/
theorem hasDerivAt_equation_parameter (p t : ℝ) (hc : 0 < Real.cos t) :
    HasDerivAt (fun q => equation q t) (parameterSlope p t) p := by
  have h := (((hasDerivAt_id p).mul_const t).sin).sub
    ((HasDerivAt.const_rpow hc ((hasDerivAt_id p).sub_const 1)).const_mul (Real.sin t))
  change HasDerivAt (fun q => equation q t) _ p at h
  apply h.congr_deriv
  dsimp [parameterSlope]
  ring

/-- The sharp constant is separated from its elementary comparison with one half. -/
theorem exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have hl : Real.log (2 : ℝ) < 1 := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) ≠ 1 by norm_num)
    linarith
  have he : (2 : ℝ) < Real.exp 1 := by
    have h := Real.exp_lt_exp.mpr hl
    simpa only [Real.exp_log (show (0 : ℝ) < 2 by norm_num)] using h
  rw [Real.exp_neg, ← one_div]
  apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
  linarith

/-- The source sign uses the retained exact entropy maximum 1/e. -/
theorem parameterSlope_angle_neg {p : ℝ} (hp : 2 < p) : parameterSlope p (angle p) < 0 := by
  have ht := (angle_spec hp).1
  have hs := sin_pos_on_interior hp ht
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  have hcl := cos_lt_one_on_interior hp ht
  have hl : 0 < -Real.log (Real.cos (angle p)) := neg_pos.mpr (Real.log_neg hc hcl)
  have hpow : Real.cos (angle p) ^ (p - 1) ≤ Real.cos (angle p) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hc hcl (show (1 : ℝ) < p - 1 by linarith)
    simpa only [Real.rpow_one] using h.le
  have hgain : Real.sin (angle p) * Real.cos (angle p) ^ (p - 1) *
      (-Real.log (Real.cos (angle p))) ≤ Real.sin (angle p) * Real.exp (-1) := by
    calc
      _ ≤ Real.sin (angle p) * Real.cos (angle p) * (-Real.log (Real.cos (angle p))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hs.le) hl.le
      _ = Real.sin (angle p) * (-Real.cos (angle p) * Real.log (Real.cos (angle p))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (CF.P01.neg_mul_log_le_exp_neg_one hc) hs.le
  have hdc : delta p < Real.pi / 3 := by linarith [delta_lt_sixth_pi hp, Real.pi_pos]
  have hcos : (1 : ℝ) / 2 < Real.cos (delta p) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (delta_pos hp).le
      (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hdc
    simpa only [Real.cos_pi_div_three] using h
  have hstrict : Real.sin (angle p) * Real.exp (-1) < angle p * Real.cos (delta p) :=
    lt_trans (mul_lt_mul_of_pos_right (Real.sin_lt ht.1) (Real.exp_pos _))
      (mul_lt_mul_of_pos_left (lt_trans exp_neg_one_lt_half hcos) ht.1)
  have hdcos : Real.cos (delta p) = -Real.cos (p * angle p) := by
    simp only [delta, Real.cos_pi_sub]
  rw [hdcos] at hstrict
  dsimp [parameterSlope]
  nlinarith

/-- Exact implicit derivative; neither analyticity nor the root equation is assumed. -/
theorem deriv_angle_eq {p : ℝ} (hp : 2 < p) :
    deriv angle p = -parameterSlope p (angle p) / deriv (equation p) (angle p) := by
  have ha := (contDiffAt_angle hp).differentiableAt (by simp)
  have ht := (angle_spec hp).1
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  have hsin := ((hasDerivAt_id p).mul ha.hasDerivAt).sin
  have hden := ha.hasDerivAt.sin.mul
    (ha.hasDerivAt.cos.rpow ((hasDerivAt_id p).sub_const 1) hc)
  have hchain : HasDerivAt (fun q => equation q (angle q))
      (deriv (equation p) (angle p) * deriv angle p + parameterSlope p (angle p)) p := by
    apply (hsin.sub hden).congr_deriv
    rw [(hasDerivAt_equation p (angle p) hc).deriv]
    dsimp [parameterSlope]
    have he : p - 1 - 1 = p - 2 := by ring
    rw [he]
    ring
  have hev : (fun q => equation q (angle q)) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact (angle_spec hq).2
  have hzero : HasDerivAt (fun q => equation q (angle q)) 0 p :=
    (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hev
  have hrel := hchain.unique hzero
  apply (eq_div_iff (equation_deriv_angle_neg hp).ne).mpr
  linarith

theorem deriv_angle_neg {p : ℝ} (hp : 2 < p) : deriv angle p < 0 := by
  rw [deriv_angle_eq hp]
  exact div_neg_of_pos_of_neg (neg_pos.mpr (parameterSlope_angle_neg hp))
    (equation_deriv_angle_neg hp)

theorem strictAntiOn_angle : StrictAntiOn angle (Ioi 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (2 : ℝ))
  · intro p hp
    exact (contDiffAt_angle hp).continuousAt.continuousWithinAt
  · intro p hp
    exact deriv_angle_neg (by simpa only [interior_Ioi, mem_Ioi] using hp)

/-- Exact envelope derivative, including the natural logarithmic bracket. -/
theorem hasDerivAt_constant {p : ℝ} (hp : 2 < p) :
    HasDerivAt constant
      (Real.cos (angle p) ^ p *
        (angle p * Real.tan (angle p) + Real.log (Real.cos (angle p)))) p := by
  have ha := ((contDiffAt_angle hp).differentiableAt (by simp)).hasDerivAt
  have ht := (angle_spec hp).1
  have hc := cos_pos_on_domain hp ⟨ht.1.le, ht.2.le⟩
  have h := (ha.cos.rpow (hasDerivAt_id p) hc).sub (((hasDerivAt_id p).mul ha).cos)
  change HasDerivAt (fun q => Real.cos (angle q) ^ q - Real.cos (q * angle q)) _ p
  apply h.congr_deriv
  dsimp
  rw [stationary_angle hp, Real.tan_eq_sin_div_cos, Real.rpow_sub hc, Real.rpow_one]
  field_simp [hc.ne']
  <;> ring

noncomputable def envelopeBracket (t : ℝ) : ℝ := t * Real.tan t + Real.log (Real.cos t)

/-- The exact derivative of the bracket gives positivity without another extremum. -/
theorem hasDerivAt_envelopeBracket (t : ℝ) (hc : 0 < Real.cos t) :
    HasDerivAt envelopeBracket (t / Real.cos t ^ 2) t := by
  have h := ((hasDerivAt_id t).mul
    ((Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) hc.ne')).add
      ((Real.hasDerivAt_cos t).log hc.ne')
  change HasDerivAt (fun t => t * Real.tan t + Real.log (Real.cos t)) _ t
  simp only [Real.tan_eq_sin_div_cos]
  apply h.congr_deriv
  dsimp
  field_simp [hc.ne']
  nlinarith [congrArg (fun x : ℝ => t * x) (Real.sin_sq_add_cos_sq t)]

theorem envelopeBracket_pos {t : ℝ} (ht : 0 < t) (htpi : t < Real.pi / 2) :
    0 < envelopeBracket t := by
  have hc : ∀ u ∈ Icc (0 : ℝ) t, 0 < Real.cos u := by
    intro u hu
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt hu.2 htpi⟩
  have hcont : ContinuousOn envelopeBracket (Icc 0 t) := by
    intro u hu
    exact (hasDerivAt_envelopeBracket u (hc u hu)).continuousAt.continuousWithinAt
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope envelopeBracket
    (fun u => u / Real.cos u ^ 2) ht hcont
    (fun u hu => hasDerivAt_envelopeBracket u (hc u ⟨hu.1.le, hu.2.le⟩))
  have hz : envelopeBracket 0 = 0 := by simp [envelopeBracket]
  have hpos : 0 < envelopeBracket t / t := by
    simp only [hz, sub_zero] at he
    rw [← he]
    exact div_pos hu.1 (sq_pos_of_pos (hc u ⟨hu.1.le, hu.2.le⟩))
  have h := (lt_div_iff₀ ht).mp hpos
  simpa only [zero_mul] using h

theorem deriv_constant_pos {p : ℝ} (hp : 2 < p) : 0 < deriv constant p := by
  rw [(hasDerivAt_constant hp).deriv]
  exact mul_pos
    (Real.rpow_pos_of_pos (cos_pos_on_domain hp ⟨(angle_pos hp).le, (angle_spec hp).1.2.le⟩) p)
    (envelopeBracket_pos (angle_pos hp) (angle_lt_half_pi hp))

theorem strictMonoOn_constant : StrictMonoOn constant (Ioi 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (2 : ℝ))
  · intro p hp
    exact (contDiffAt_constant hp).continuousAt.continuousWithinAt
  · intro p hp
    exact deriv_constant_pos (by simpa only [interior_Ioi, mem_Ioi] using hp)

end CF.P01.ContinuousBranch

/-!
# P01 A5: preserved endpoint limits, integer bridge and complete source contract

The endpoint limits are retained although root existence no longer depends on
an asymptotic argument. Integer constants are the previously verified objects,
not new values silently replacing them. The boundary case d=2 is explicit.
-/

open Set Filter
open scoped Topology

namespace CF.P01.ContinuousBranch

/-- The original ratio has the exact right-hand limit p at zero. -/
theorem ratio_tendsto_zero_right {p : ℝ} (hp : 2 < p) :
    Tendsto (ratio p) (𝓝[>] 0) (𝓝 p) := by
  have hn : Tendsto (fun t : ℝ => Real.sin (p * t) / t) (𝓝[>] 0) (𝓝 p) := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul p).sin).tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hs : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have h := (Real.hasDerivAt_sin (0 : ℝ)).tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hc : Tendsto (fun t : ℝ => Real.cos t ^ (p - 1)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have h := ((Real.hasDerivAt_cos (0 : ℝ)).rpow_const
      (p := p - 1) (Or.inl (by simp))).continuousAt.tendsto
    simpa only [Real.cos_zero, Real.one_rpow] using h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => (Real.sin (p * t) / t) /
      ((Real.sin t / t) * Real.cos t ^ (p - 1))) (𝓝[>] 0) (𝓝 p) := by
    have h := hn.div (hs.mul hc) (by norm_num : (1 : ℝ) * 1 ≠ 0)
    change Tendsto (fun t : ℝ => (Real.sin (p * t) / t) /
      ((Real.sin t / t) * Real.cos t ^ (p - 1))) (𝓝[>] 0) (𝓝 (p / (1 * 1))) at h
    simpa only [one_mul, div_one] using h
  have hu0 : ∀ᶠ t : ℝ in 𝓝 0, t < Real.pi / p :=
    Iio_mem_nhds (div_pos Real.pi_pos (show 0 < p by linarith))
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi / p :=
    hu0.filter_mono nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, hu] with t ht htu
  have ht0 : 0 < t := ht
  have hti : t ∈ Ioo 0 (Real.pi / p) := ⟨ht0, htu⟩
  have hsn := (sin_pos_on_interior hp hti).ne'
  have hcn := (Real.rpow_pos_of_pos (cos_pos_on_domain hp ⟨ht0.le, htu.le⟩) (p - 1)).ne'
  dsimp [ratio, denominator]
  field_simp [ht0.ne', hsn, hcn]
  <;> ring

/-- At the upper endpoint the ratio is continuous with value zero. -/
theorem ratio_tendsto_upper {p : ℝ} (hp : 2 < p) :
    Tendsto (ratio p) (𝓝 (Real.pi / p)) (𝓝 (0 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have ht : 0 < Real.pi / p := div_pos Real.pi_pos hp0
  have hc := cos_pos_on_domain hp ⟨ht.le, le_rfl⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi ht
    (by linarith [upper_lt_half_pi hp, Real.pi_pos])
  have he : p * (Real.pi / p) = Real.pi := by field_simp [hp0.ne']
  have hz : ratio p (Real.pi / p) = 0 := by simp [ratio, he]
  simpa only [hz] using (hasDerivAt_ratio p (Real.pi / p) hs hc).continuousAt.tendsto

/-- Full uniqueness of the global optimizer on the closed source interval. -/
theorem exists_unique_global_maximizer {p : ℝ} (hp : 2 < p) :
    ∃! t, t ∈ Icc 0 (Real.pi / p) ∧
      ∀ u ∈ Icc 0 (Real.pi / p), value p u ≤ value p t := by
  have hta : angle p ∈ Icc 0 (Real.pi / p) :=
    ⟨(angle_pos hp).le, (angle_spec hp).1.2.le⟩
  refine ⟨angle p, ⟨hta, fun u hu => value_le_constant hp hu⟩, ?_⟩
  rintro t ⟨ht, hmax⟩
  apply (value_eq_constant_iff hp ht).mp
  exact le_antisymm (value_le_constant hp ht) (hmax (angle p) hta)

/-- The strict endpoint comparison used by the stability article P13. -/
theorem constant_gt_endpoint {p : ℝ} (hp : 2 < p) :
    1 + Real.cos (Real.pi / p) ^ p < constant p := by
  have hp0 : 0 < p := by linarith
  have ht : (Real.pi / p) ∈ Icc 0 (Real.pi / p) :=
    ⟨(div_pos Real.pi_pos hp0).le, le_rfl⟩
  have h := value_lt_constant_of_ne hp ht (angle_spec hp).1.2.ne'
  have he : p * (Real.pi / p) = Real.pi := by field_simp [hp0.ne']
  simpa only [value, he, Real.cos_pi, sub_neg_eq_add, add_comm] using h

theorem constant_gt_one {p : ℝ} (hp : 2 < p) : 1 < constant p := by
  have hc := cos_pos_on_domain hp
    ⟨(div_pos Real.pi_pos (show 0 < p by linarith)).le, le_rfl⟩
  have hpow := Real.rpow_pos_of_pos hc p
  linarith [constant_gt_endpoint hp]

/-- The real-parameter objective agrees with the old integer objective. -/
theorem value_natCast (d : ℕ) (t : ℝ) : value (d : ℝ) t = CF.P01.scalarAngleValue d t := by
  simp only [value, CF.P01.scalarAngleValue, Real.rpow_natCast]

/-- Exact identification with the previously formalized integer sharp constant. -/
theorem constant_natCast_of_three {d : ℕ} (hd : 3 ≤ d) :
    constant (d : ℝ) = CF.P01.sharpScalarConstant d := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have he := CF.P01.sharpScalarConstant_eq_of_maximizer (show 2 ≤ d by omega)
    (angle (d : ℝ)) (angle_pos hp).le (angle_spec hp).1.2.le
    (fun t ht0 htpi => by
      simpa only [constant, value_natCast] using value_le_constant hp ⟨ht0, htpi⟩)
  simpa only [constant, value_natCast] using he.symm

@[simp] theorem angle_two : angle 2 = Real.pi / 2 := by simp [angle]

@[simp] theorem constant_two : constant 2 = 1 := by
  have he : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  simp only [constant, angle_two, value, Real.rpow_two, he, Real.cos_pi_div_two,
    Real.cos_pi]
  norm_num

/-- The integer boundary case is attained at pi/2, not at an interior point. -/
theorem sharpScalarConstant_two_eq_one : CF.P01.sharpScalarConstant 2 = 1 := by
  have hv : CF.P01.scalarAngleValue 2 (Real.pi / 2) = 1 := by
    have he : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    simp [CF.P01.scalarAngleValue, he]
  have he := CF.P01.sharpScalarConstant_eq_of_maximizer (by norm_num : 2 ≤ 2)
    (Real.pi / 2) (by positivity) (by norm_num)
    (fun t _ _ => by rw [hv]; exact CF.P01.scalarAngleValue_two_le_one t)
  exact he.trans hv

/-- The old and new constants agree in every integer dimension of P01. -/
theorem constant_natCast {d : ℕ} (hd : 2 ≤ d) :
    constant (d : ℝ) = CF.P01.sharpScalarConstant d := by
  by_cases he : d = 2
  · subst d
    simpa only [Nat.cast_ofNat, constant_two] using sharpScalarConstant_two_eq_one.symm
  · exact constant_natCast_of_three (by omega)

/-- All scalar inputs explicitly cited by P13, for its actual domain d>=3. -/
theorem stability_scalar_inputs {d : ℕ} (hd : 3 ≤ d) :
    Real.pi / ((d : ℝ) + 1) < angle (d : ℝ) ∧
    angle (d : ℝ) < Real.pi / (d : ℝ) ∧
    deriv (deriv (CF.P01.scalarAngleValue d)) (angle (d : ℝ)) < 0 ∧
    Real.sin ((d : ℝ) * angle (d : ℝ)) =
      Real.sin (angle (d : ℝ)) * Real.cos (angle (d : ℝ)) ^ (d - 1) ∧
    1 + Real.cos (Real.pi / (d : ℝ)) ^ d < CF.P01.sharpScalarConstant d := by
  have hp : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hv : value (d : ℝ) = CF.P01.scalarAngleValue d := funext (value_natCast d)
  have he : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  refine ⟨(angle_localized hp).1, (angle_localized hp).2, ?_, ?_, ?_⟩
  · simpa only [hv] using second_deriv_angle_neg hp
  · simpa only [he, Real.rpow_natCast] using stationary_angle hp
  · simpa only [constant_natCast_of_three hd, Real.rpow_natCast] using constant_gt_endpoint hp

/-- Complete source continuous-branch contract: no conclusion is omitted. -/
theorem source_continuous_branch {p : ℝ} (hp : 2 < p) :
    (∃! t, t ∈ Icc 0 (Real.pi / p) ∧
      ∀ u ∈ Icc 0 (Real.pi / p), value p u ≤ value p t) ∧
    Real.pi / (p + 1) < angle p ∧ angle p < Real.pi / p ∧
    Real.sin (p * angle p) = Real.sin (angle p) * Real.cos (angle p) ^ (p - 1) ∧
    deriv (deriv (value p)) (angle p) < 0 ∧
    AnalyticAt ℝ angle p ∧ AnalyticAt ℝ constant p ∧
    deriv angle p < 0 ∧
    HasDerivAt constant (Real.cos (angle p) ^ p *
      (angle p * Real.tan (angle p) + Real.log (Real.cos (angle p)))) p ∧
    0 < deriv constant p ∧
    0 < delta p ∧ delta p < min (angle p) (min (Real.pi / 6) (Real.pi / 2 - angle p)) := by
  exact ⟨exists_unique_global_maximizer hp, (angle_localized hp).1, (angle_localized hp).2,
    stationary_angle hp, second_deriv_angle_neg hp, analyticAt_angle hp, analyticAt_constant hp,
    deriv_angle_neg hp, hasDerivAt_constant hp, deriv_constant_pos hp, delta_bounds hp⟩

end CF.P01.ContinuousBranch
