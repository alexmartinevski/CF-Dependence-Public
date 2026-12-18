import CF.P01.FourTermLocalTaylor
import CF.P01.LargeParameterTransfer
import CF.P01.FourTermAlgebra
import Mathlib.Tactic.FunProp

namespace CF.P01.FourTermTrialExpansion
open Filter Asymptotics CF.P01.LargeParameter
open scoped Topology
noncomputable section

def trialAngle (p : ℝ) := Real.pi/(p+1)

theorem trialAngle_isBigO_inv : trialAngle =O[atTop] (fun p : ℝ => 1/p) := by
  apply IsBigO.of_bound Real.pi
  filter_upwards [eventually_gt_atTop (2:ℝ)] with p hp
  have hp0 : 0 < p := by linarith
  have hpa : 0 < p+1 := by linarith
  simp only [trialAngle,Real.norm_eq_abs,abs_of_pos (div_pos Real.pi_pos hpa),
    abs_of_pos (one_div_pos.mpr hp0)]
  simpa only [div_eq_mul_inv,mul_one,one_mul] using
    (div_le_div_of_nonneg_left Real.pi_pos.le hp0 (show p ≤ p+1 by linarith))

theorem trialAngle_tendsto_zero : Tendsto trialAngle atTop (𝓝 0) :=
  trialAngle_isBigO_inv.trans_tendsto (by simpa only [one_div] using
    (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0)))

def cosinePoly (a u : ℝ) := 1-a^2*u^2/2+a^2*u^3+(a^4/24-3*a^2/2)*u^4
def logarithmPoly (a u : ℝ) := -a^2*u/2+a^2*u^2-(3*a^2/2+a^4/12)*u^3+
  (2*a^2+a^4/3)*u^4
def cosineTail (a u : ℝ) := -a^2*(a^2*u^3+4*a^2*u^2+6*a^2*u+4*a^2-
  36*u^3-120*u^2-132*u-48)/(24*(1+u)^4)
def logarithmTail (a u : ℝ) := -a^2*(4*a^2*u^3+15*a^2*u^2+20*a^2*u+10*a^2+
  24*u^3+78*u^2+84*u+30)/(12*(1+u)^4)

theorem cosine_identity (a u : ℝ) (h : 1+u ≠ 0) :
    (1-(a*u/(1+u))^2/2+(a*u/(1+u))^4/24)-cosinePoly a u =
      u^5*cosineTail a u := by
  unfold cosinePoly cosineTail
  field_simp [h]
  <;> ring

theorem logarithm_identity (a u : ℝ) (h : 1+u ≠ 0) :
    -(a*u/(1+u))^2/2-(a*u/(1+u))^4/12-u*logarithmPoly a u =
      u^6*logarithmTail a u := by
  unfold logarithmPoly logarithmTail
  field_simp [h]
  <;> ring

theorem tail_bound (R : ℝ → ℝ) (hR : ContinuousAt R 0) (k : ℕ) :
    (fun p : ℝ => (1/p)^k*R (1/p)) =O[atTop] (fun p => (1/p)^k) := by
  have h : (fun p : ℝ => R (1/p)) =O[atTop] (fun _ : ℝ => (1:ℝ)) := hR.isBigO.comp_tendsto
    (show Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) by simpa only [one_div] using tendsto_inv_atTop_zero)
  simpa only [Function.comp_def,mul_one] using
    (isBigO_refl (fun p : ℝ => (1/p)^k) atTop).mul h

theorem trialAngle_reciprocal (p : ℝ) (hp : p ≠ 0) (hp1 : p+1 ≠ 0) :
    trialAngle p = Real.pi*(1/p)/(1+1/p) := by
  unfold trialAngle
  field_simp
  <;> ring

theorem cosine_expansion :
    (fun p : ℝ => Real.cos (trialAngle p)-cosinePoly Real.pi (1/p))
      =O[atTop] (fun p => (1/p)^5) := by
  have h₁ := ((FourTermLocalTaylor.cos_quartic.comp_tendsto trialAngle_tendsto_zero).trans
    (trialAngle_isBigO_inv.pow 6)).trans (inv_pow_isBigO_of_le (by omega : 5 ≤ 6))
  have h₂ := tail_bound (cosineTail Real.pi) (by unfold cosineTail; fun_prop (disch := norm_num)) 5
  refine (h₁.add h₂).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (2:ℝ)] with p hp
  have hn : 1+1/p ≠ 0 := by positivity
  have hi := cosine_identity Real.pi (1/p) hn
  rw [← trialAngle_reciprocal p (by linarith) (by linarith)] at hi
  dsimp only [Function.comp_def]
  linarith

theorem exponent_expansion :
    (fun p : ℝ => p*Real.log (Real.cos (trialAngle p))-logarithmPoly Real.pi (1/p))
      =O[atTop] (fun p => (1/p)^5) := by
  have h₁ := (FourTermLocalTaylor.log_cos_quartic.comp_tendsto trialAngle_tendsto_zero).trans
    (trialAngle_isBigO_inv.pow 6)
  have h₂ := tail_bound (logarithmTail Real.pi) (by unfold logarithmTail; fun_prop (disch := norm_num)) 6
  have h₃ : (fun p : ℝ => Real.log (Real.cos (trialAngle p))-(1/p)*logarithmPoly Real.pi (1/p))
      =O[atTop] (fun p => (1/p)^6) := by
    refine (h₁.add h₂).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (2:ℝ)] with p hp
    have hi := logarithm_identity Real.pi (1/p) (by positivity)
    rw [← trialAngle_reciprocal p (by linarith) (by linarith)] at hi
    dsimp only [Function.comp_def]
    linarith
  have hm := parameter_pow_mul_isBigO_inv_pow (m:=1) (n:=5) h₃
  refine hm.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (2:ℝ)] with p hp
  simp only [pow_one]
  field_simp
  <;> ring

end
end CF.P01.FourTermTrialExpansion
#print axioms CF.P01.FourTermTrialExpansion.exponent_expansion
