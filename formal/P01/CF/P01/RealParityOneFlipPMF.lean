import CF.P01.RealParityOneFlip
import CF.P01.RealIntervalWitness

/-!
# P01 A22: genuine finite PMF from one-flip anchor weights

An anchor a on the unit-sign cube receives real mass 1-W; the d
single-flip neighbors receive masses w_i, with W=Σw_i≤1.
These nonnegative weights define an actual PMF on Fin(d+1),
so their expectation identities are probability theorems rather
than purely algebraic weighted-sum assertions.

This realizes the extremal prescribed-mean construction in the
regime W≤1; the complementary saturated-parity regime requires
a separate induction on whole sign laws.
-/

open MeasureTheory

namespace CF.P01.RealParityOneFlip

/-- Atom zero is the anchor; atom i+1 is its one-coordinate flip. -/
noncomputable def mass {d : ℕ} (w : Fin d → ℝ) :
    Fin (d + 1) → ℝ :=
  Fin.cases (1 - ∑ i : Fin d, w i) (fun i => w i)

theorem mass_nonneg {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : Fin d, w i) ≤ 1) :
    ∀ k : Fin (d + 1), 0 ≤ mass w k := by
  intro k
  induction k using Fin.cases with
  | zero =>
      simpa [mass] using (sub_nonneg.mpr hW)
  | succ i =>
      simpa [mass] using hw i

theorem mass_sum_eq_one {d : ℕ} (w : Fin d → ℝ) :
    (∑ k : Fin (d + 1), mass w k) = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [mass, Fin.cases_zero, Fin.cases_succ]
  ring

noncomputable def oneFlipPMF {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : Fin d, w i) ≤ 1) :
    PMF (Fin (d + 1)) := by
  have hnn : ∀ k : Fin (d + 1), 0 ≤ mass w k :=
    mass_nonneg w hw hW
  have hsum : (∑ k : Fin (d + 1), ENNReal.ofReal (mass w k)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn k)]
    rw [mass_sum_eq_one]
    norm_num
  exact PMF.ofFintype (fun k => ENNReal.ofReal (mass w k)) hsum

noncomputable def oneFlipMeasure {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : Fin d, w i) ≤ 1) :
    Measure (Fin (d + 1)) :=
  (oneFlipPMF w hw hW).toMeasure

theorem oneFlipMeasure_probability {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : Fin d, w i) ≤ 1) :
    IsProbabilityMeasure (oneFlipMeasure w hw hW) := by
  unfold oneFlipMeasure
  infer_instance

@[simp] theorem oneFlipPMF_apply {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : Fin d, w i) ≤ 1)
    (k : Fin (d + 1)) :
    oneFlipPMF w hw hW k = ENNReal.ofReal (mass w k) := by
  rfl

theorem oneFlipPMF_toReal {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : Fin d, w i) ≤ 1)
    (k : Fin (d + 1)) :
    (oneFlipPMF w hw hW k).toReal = mass w k := by
  rw [oneFlipPMF_apply, ENNReal.toReal_ofReal (mass_nonneg w hw hW k)]

theorem oneFlip_integral {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : (∑ i : Fin d, w i) ≤ 1)
    (f : Fin (d + 1) → ℝ) :
    (∫ k, f k ∂oneFlipMeasure w hw hW) =
      (1 - ∑ i : Fin d, w i) * f 0 +
        ∑ i : Fin d, w i * f i.succ := by
  change (∫ k, f k ∂(oneFlipPMF w hw hW).toMeasure) = _
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, oneFlipPMF_toReal]
  rw [Fin.sum_univ_succ]
  simp only [mass, Fin.cases_zero, Fin.cases_succ]

/-- Exact value at the anchor atom and its single-flip atoms. -/
def sample {d : ℕ} (a : Fin d → ℝ)
    (j : Fin d) : Fin (d + 1) → ℝ :=
  Fin.cases (a j) (fun i => flip a i j)

theorem sample_measurable {d : ℕ} (a : Fin d → ℝ) (j : Fin d) :
    Measurable (sample a j) :=
  measurable_of_finite _

theorem sample_marginal {d : ℕ} (a m : Fin d → ℝ)
    (haAbs : ∀ i, |a i| = 1) (haSq : ∀ i, a i ^ 2 = 1)
    (hm : ∀ i, |m i| ≤ 1)
    (hW : (∑ i : Fin d, flipWeight a m i) ≤ 1)
    (j : Fin d) :
    (∫ k, sample a j k ∂
      oneFlipMeasure (flipWeight a m)
        (fun i => flipWeight_nonneg a m haAbs hm i) hW) = m j := by
  rw [oneFlip_integral]
  simpa only [sample, Fin.cases_zero, Fin.cases_succ] using
    weighted_flip_marginal_eq_mean a m haSq j

/-- Joint product expectation is the anchor product, corrected by
the exact total flip probability. -/
theorem sample_joint {d : ℕ} (a w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hW : (∑ i : Fin d, w i) ≤ 1) :
    (∫ k, ∏ j : Fin d, sample a j k ∂
      oneFlipMeasure w hw hW) =
        (∏ j : Fin d, a j) * (1 - 2 * ∑ i : Fin d, w i) := by
  rw [oneFlip_integral]
  simpa only [sample, Fin.cases_zero, Fin.cases_succ] using
    (weighted_flip_product a w)

end CF.P01.RealParityOneFlip

#print axioms CF.P01.RealParityOneFlip.oneFlipMeasure_probability
#print axioms CF.P01.RealParityOneFlip.sample_marginal
#print axioms CF.P01.RealParityOneFlip.sample_joint
