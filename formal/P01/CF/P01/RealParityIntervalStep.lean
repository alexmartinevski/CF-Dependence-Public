import CF.P01.RealParityTransport

/-! Exact projection of the two-event constraints onto an old interval.
The witness is explicit: r = max lo |q-t|. -/
namespace CF.P01.RealParityTransport

theorem xor_step_bounds (lo hi q r t : ℝ) (hrlo : lo ≤ r) (hrhi : r ≤ hi)
    (hl : |r-q| ≤ t) (hu : t ≤ 1-|1-r-q|) :
    xorLower lo hi q ≤ t ∧ t ≤ xorUpper lo hi q := by
  have ha := abs_le.mp hl
  have hb : |1-r-q| ≤ 1-t := by linarith
  have hc := abs_le.mp hb
  constructor
  · unfold xorLower
    exact max_le (le_trans (abs_nonneg _) hl) (max_le (by linarith) (by linarith))
  · unfold xorUpper
    have h : max 0 (max (lo-(1-q)) ((1-q)-hi)) ≤ 1-t :=
      max_le (by have := abs_nonneg (1-r-q); linarith) (max_le (by linarith) (by linarith))
    linarith

theorem xor_step_witness (lo hi q t : ℝ)
    (hlo : 0 ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl : xorLower lo hi q ≤ t) (hu : t ≤ xorUpper lo hi q) :
    ∃ r, lo ≤ r ∧ r ≤ hi ∧ |r-q| ≤ t ∧ t ≤ 1-|1-r-q| := by
  have hl' := max_le_iff.mp hl
  have hl'' := max_le_iff.mp hl'.2
  have hb : max 0 (max (lo-(1-q)) ((1-q)-hi)) ≤ 1-t := by
    unfold xorUpper at hu; linarith
  have hu' := max_le_iff.mp hb
  have hu'' := max_le_iff.mp hu'.2
  let r := max lo (max (q-t) (t-q))
  have hrlo : lo ≤ r := le_max_left _ _
  have hr1 : q-t ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr2 : t-q ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hrhi : r ≤ hi := max_le horder (max_le (by linarith) (by linarith))
  have hr3 : r ≤ q+t := max_le (by linarith) (max_le (by linarith) (by linarith))
  have hr4 : r ≤ 2-q-t := max_le (by linarith) (max_le (by linarith) (by linarith))
  refine ⟨r, hrlo, hrhi, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have h : |1-r-q| ≤ 1-t := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem xor_interval_projection (lo hi q t : ℝ)
    (hlo : 0 ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∃ r, lo ≤ r ∧ r ≤ hi ∧ |r-q| ≤ t ∧ t ≤ 1-|1-r-q|) ↔
      (xorLower lo hi q ≤ t ∧ t ≤ xorUpper lo hi q) := by
  constructor
  · rintro ⟨r,hrlo,hrhi,hl,hu⟩
    exact xor_step_bounds lo hi q r t hrlo hrhi hl hu
  · rintro ⟨hl,hu⟩
    exact xor_step_witness lo hi q t hlo horder hhi hq0 hq1 hl hu

theorem xor_interval_bounds (lo hi q : ℝ)
    (hlo : 0 ≤ lo) (horder : lo ≤ hi) (hhi : hi ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ xorLower lo hi q ∧ xorLower lo hi q ≤ xorUpper lo hi q ∧
      xorUpper lo hi q ≤ 1 := by
  have hpair : |lo-q| ≤ 1-|1-lo-q| := by
    by_cases h : 0 ≤ lo-q
    · rw [abs_of_nonneg h]
      have hb : |1-lo-q| ≤ 1-(lo-q) := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [abs_of_neg (lt_of_not_ge h)]
      have hb : |1-lo-q| ≤ 1+(lo-q) := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have h := xor_step_bounds lo hi q lo |lo-q| le_rfl horder le_rfl hpair
  refine ⟨le_max_left _ _, le_trans h.1 h.2, ?_⟩
  unfold xorUpper
  have := le_max_left (0 : ℝ) (max (lo-(1-q)) ((1-q)-hi))
  linarith

end CF.P01.RealParityTransport
#print axioms CF.P01.RealParityTransport.xor_interval_projection
