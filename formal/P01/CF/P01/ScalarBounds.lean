import CF.P01.ChebyshevBridge

/-!
# FORM P01 R91: natural scalar bounds

The exact maximum from R89 is bounded above by 2 and below by
its saturated endpoint. All coefficients come from the source
trigonometric identity and ordinary real-order lemmas.
-/

namespace CF.P01

open MeasureTheory

theorem scalarAngleValue_nonneg {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ)) :
    0 ≤ scalarAngleValue d α := by
  obtain ⟨W, hunit, hmean, hdef⟩ :=
    scalar_equal_angle_attained hd α hα0 hαπ
  change 0 ≤ Real.cos α ^ d - Real.cos ((d : ℝ) * α)
  rw [← hdef]
  exact norm_nonneg _

theorem scalarAngleValue_endpoint {d : ℕ} (hd : 2 ≤ d) :
    scalarAngleValue d (Real.pi / (d : ℝ)) =
      1 + Real.cos (Real.pi / (d : ℝ)) ^ d := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hmul : (d : ℝ) * (Real.pi / (d : ℝ)) = Real.pi := by
    field_simp [ne_of_gt hdpos]
  dsimp [scalarAngleValue]
  rw [hmul, Real.cos_pi] <;> ring

theorem scalarAngleValue_le_two {d : ℕ} (hd : 2 ≤ d)
    (α : ℝ) (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi / (d : ℝ)) :
    scalarAngleValue d α ≤ 2 := by
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hαhalf : α ≤ Real.pi / 2 := by
    have hπdiv : Real.pi / (d : ℝ) ≤ Real.pi / 2 := by
      apply (div_le_iff₀ hdpos).2
      calc
        Real.pi = (Real.pi / 2) * 2 := by ring
        _ ≤ (Real.pi / 2) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
    exact hαπ.trans hπdiv
  have hcos0 : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα0], hαhalf⟩
  have hcos1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hpow : Real.cos α ^ d ≤ 1 := by
    calc
      Real.cos α ^ d ≤ (1 : ℝ) ^ d := pow_le_pow_left₀ hcos0 hcos1 d
      _ = 1 := one_pow d
  have hcoslower : -1 ≤ Real.cos ((d : ℝ) * α) :=
    Real.neg_one_le_cos _
  dsimp [scalarAngleValue]
  linarith

theorem scalarAngleValue_universal_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ Real.pi / (d : ℝ) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / (d : ℝ) →
        scalarAngleValue d β ≤ scalarAngleValue d α) ∧
      (1 + Real.cos (Real.pi / (d : ℝ)) ^ d ≤
        scalarAngleValue d α) ∧
      scalarAngleValue d α ≤ 2 := by
  obtain ⟨α, hα, hmax⟩ := scalarAngleValue_max_exists hd
  have hdposNat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdposNat
  refine ⟨α, hα.1, hα.2, ?_, ?_, ?_⟩
  · intro β hβ0 hβπ
    exact hmax β ⟨hβ0, hβπ⟩
  · rw [← scalarAngleValue_endpoint hd]
    exact hmax _ ⟨div_nonneg Real.pi_pos.le hdpos.le, le_rfl⟩
  · exact scalarAngleValue_le_two hd α hα.1 hα.2

end CF.P01

#print axioms CF.P01.scalarAngleValue_nonneg
#print axioms CF.P01.scalarAngleValue_endpoint
#print axioms CF.P01.scalarAngleValue_le_two
#print axioms CF.P01.scalarAngleValue_universal_bounds
