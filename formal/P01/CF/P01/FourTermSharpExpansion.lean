import CF.P01.FourTermTrialExpansion
import CF.P01.FourTermExponential
import CF.P01.FourTermIncrement

namespace CF.P01.FourTermSharpExpansion
open Filter Asymptotics CF.P01.LargeParameter CF.P01.FourTermTrialExpansion
open CF.P01.FourTermExponential CF.P01.FourTermIncrement
open scoped Topology
noncomputable section

def exponentialApprox (a u : ℝ) := expPoly (-a^2/2) (a^2)
  (-(3*a^2/2+a^4/12)) (2*a^2+a^4/3) u

theorem logarithm_eq_poly (a u : ℝ) : logarithmPoly a u =
    poly (-a^2/2) (a^2) (-(3*a^2/2+a^4/12)) (2*a^2+a^4/3) u := by
  unfold logarithmPoly poly
  ring

theorem real_power_expansion :
    (fun p : ℝ => Real.rpow (Real.cos (trialAngle p)) p-exponentialApprox Real.pi (1/p))
      =O[atTop] (fun p => (1/p)^5) := by
  have hu : Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0))
  have hg : Tendsto (fun p : ℝ => logarithmPoly Real.pi (1/p)) atTop (𝓝 0) := by
    simp only [logarithm_eq_poly]
    exact (polynomial_tendsto _ _ _ _).comp hu
  have h₁ := exp_transfer exponent_expansion hg
  have h₂ := (exp_polynomial (-(Real.pi^2)/2) (Real.pi^2)
    (-(3*Real.pi^2/2+Real.pi^4/12)) (2*Real.pi^2+Real.pi^4/3)).comp_tendsto hu
  refine (h₁.add h₂).congr' ?_ Filter.EventuallyEq.rfl
  have hc : Tendsto (fun p : ℝ => Real.cos (trialAngle p)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.cos_zero] using (Real.continuous_cos.tendsto (0:ℝ)).comp trialAngle_tendsto_zero
  filter_upwards [hc.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with p hp
  dsimp only [Function.comp_def]
  rw [Real.rpow_eq_pow,Real.rpow_def_of_pos hp]
  rw [logarithm_eq_poly]
  unfold exponentialApprox
  rw [mul_comm p (Real.log (Real.cos (trialAngle p)))]
  ring

theorem four_term_from_gain (C : ℝ → ℝ)
    (hGain : (fun p : ℝ => C p-(Real.cos (trialAngle p)+Real.rpow (Real.cos (trialAngle p)) p)-
      (Real.pi^6/8)*(1/p)^4) =O[atTop] (fun p => (1/p)^5)) :
    (fun p : ℝ => C p-fourTermPoly (Real.pi^2) (1/p))
      =O[atTop] (fun p => (1/p)^5) := by
  have h := (hGain.add cosine_expansion).add real_power_expansion
  apply h.congr_left
  intro p
  unfold exponentialApprox expPoly cosinePoly fourTermPoly
    coeffOne coeffTwo coeffThree coeffFour
  ring


end
end CF.P01.FourTermSharpExpansion
#print axioms CF.P01.FourTermSharpExpansion.four_term_from_gain
