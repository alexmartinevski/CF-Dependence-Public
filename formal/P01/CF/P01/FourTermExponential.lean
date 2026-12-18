import CF.P01.FourTermLocalTaylor
import CF.P01.LargeParameterTransfer

namespace CF.P01.FourTermExponential
open Filter Asymptotics CF.P01.LargeParameter
open scoped Topology
noncomputable section

def poly (a b c d u : ℝ) := u*(a+u*(b+u*(c+u*d)))
def expPoly (a b c d u : ℝ) := 1+a*u+(b+a^2/2)*u^2+
  (c+a*b+a^3/6)*u^3+(d+a*c+b^2/2+a^2*b/2+a^4/24)*u^4
def tail (a b c d u : ℝ) :=
  let K := c+u*d
  let J := b+u*K
  let H := a+u*J
  (2*a*d+2*b*K+u*K^2)/2+(3*a^2*K+3*a*J^2+u*J^3)/6+
    J*(H^3+H^2*a+H*a^2+a^3)/24

theorem exact_identity (a b c d u : ℝ) :
    (1+poly a b c d u+(poly a b c d u)^2/2+(poly a b c d u)^3/6+
      (poly a b c d u)^4/24)-expPoly a b c d u = u^5*tail a b c d u := by
  unfold poly expPoly tail
  ring

theorem polynomial_isBigO (a b c d : ℝ) : poly a b c d =O[𝓝 0] (fun u => u) := by
  have h : ContinuousAt (fun u : ℝ => a+u*(b+u*(c+u*d))) 0 := by fun_prop
  change (fun u : ℝ => u*(a+u*(b+u*(c+u*d)))) =O[𝓝 0] (fun u => u)
  simpa only [mul_one] using (isBigO_refl (fun u : ℝ => u) (𝓝 0)).mul h.isBigO

theorem polynomial_tendsto (a b c d : ℝ) : Tendsto (poly a b c d) (𝓝 0) (𝓝 0) := by
  simpa [poly] using (show Continuous (poly a b c d) by unfold poly; fun_prop).tendsto 0

theorem exp_polynomial (a b c d : ℝ) :
    (fun u => Real.exp (poly a b c d u)-expPoly a b c d u)
      =O[𝓝 0] (fun u : ℝ => u^5) := by
  have h := (FourTermLocalTaylor.exp_quartic.comp_tendsto (polynomial_tendsto a b c d)).trans
    ((polynomial_isBigO a b c d).pow 5)
  have hc : ContinuousAt (tail a b c d) 0 := by unfold tail; fun_prop
  have hr : (fun u : ℝ => u^5*tail a b c d u) =O[𝓝 0] (fun u => u^5) := by
    simpa only [mul_one] using (isBigO_refl (fun u : ℝ => u^5) (𝓝 0)).mul hc.isBigO
  apply (h.add hr).congr_left
  intro u
  dsimp only [Function.comp_def]
  have hi := exact_identity a b c d u
  linarith

theorem exp_transfer {f g : ℝ → ℝ}
    (h : (fun p => f p-g p) =O[atTop] (fun p => (1/p)^5))
    (hg : Tendsto g atTop (𝓝 0)) :
    (fun p => Real.exp (f p)-Real.exp (g p)) =O[atTop] (fun p => (1/p)^5) := by
  have hz : Tendsto (fun p => f p-g p) atTop (𝓝 0) :=
    (h.trans (by simpa only [pow_one] using inv_pow_isBigO_of_le (by omega : 1 ≤ 5))).trans_tendsto
      (by simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0)))
  have he : (fun x : ℝ => Real.exp x-1) =O[𝓝 0] (fun x => x) := by
    simpa using Real.exp_sub_sum_range_isBigO_pow 1
  have hb : (fun p : ℝ => Real.exp (g p)) =O[atTop] (fun _ : ℝ => (1:ℝ)) :=
    (Real.continuous_exp.continuousAt (x:=0)).isBigO.comp_tendsto hg
  have hr := hb.mul ((he.comp_tendsto hz).trans h)
  refine hr.congr (fun p => ?_) (fun p => by simp)
  dsimp only [Function.comp_def]
  have hi : Real.exp (g p)*Real.exp (f p-g p) = Real.exp (f p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith

end
end CF.P01.FourTermExponential
#print axioms CF.P01.FourTermExponential.exp_transfer
