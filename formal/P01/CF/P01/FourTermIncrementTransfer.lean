import CF.P01.FourTermSharpExpansion

namespace CF.P01.FourTermSharpExpansion
open Filter Asymptotics CF.P01.LargeParameter CF.P01.FourTermIncrement
open scoped Topology

theorem shifted_inverse_bound (n : ℕ) :
    (fun p : ℝ => (1/(p+1))^n) =O[atTop] (fun p => (1/p)^n) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop (1:ℝ)] with p hp
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < p+1 := by linarith
  have hb : 1/(p+1) ≤ 1/p := one_div_le_one_div_of_le hp0 (by linarith)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (one_div_pos.mpr hs0).le n),
    abs_of_nonneg (pow_nonneg (one_div_pos.mpr hp0).le n),one_mul] using
      pow_le_pow_left₀ (one_div_pos.mpr hs0).le hb n

theorem increment_from_expansion (C : ℝ → ℝ)
    (hC : (fun p : ℝ => C p-fourTermPoly (Real.pi^2) (1/p))
      =O[atTop] (fun p => (1/p)^5)) :
    (fun p : ℝ => C (p+1)-C p-
      (Real.pi^2/2*(1/p)^2-Real.pi^2*(Real.pi^2+6)/4*(1/p)^3))
      =O[atTop] (fun p => (1/p)^4) := by
  have hs := (hC.comp_tendsto
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id)).trans (shifted_inverse_bound 5)
  have hr := (hs.sub hC).trans (inv_pow_isBigO_of_le (by omega : 4 ≤ 5))
  have ht := (fourTermPoly_increment_isBigO (Real.pi^2)).comp_tendsto
    (show Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) by simpa only [one_div] using tendsto_inv_atTop_zero)
  refine (hr.add ht).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1:ℝ)] with p hp
  dsimp only [Function.comp_def,id]
  have he : (1/p)/(1+1/p) = 1/(p+1) := by field_simp <;> ring
  rw [he]
  ring


end CF.P01.FourTermSharpExpansion
#print axioms CF.P01.FourTermSharpExpansion.increment_from_expansion
