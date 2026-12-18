import CF.P01.RealVectorFourierBridge

/-!
# FORM P01 R103 — the sharp integer constants never reach two

This follows from strict dimensional growth (R99) and the verified
non-strict upper bound for the following dimension (R95).
It does not assume real-parameter continuity, uniqueness, or calculus.
-/

namespace CF.P01

theorem sharpScalarConstant_strict_lt_two
    {d : ℕ} (hd : 2 ≤ d) :
    sharpScalarConstant d < 2 := by
  have hdSucc : 2 ≤ d + 1 := by omega
  have hNext := (sharpScalarConstant_rate hdSucc).1
  have hGrowth := sharpScalarConstant_strict_succ hd
  linarith

end CF.P01

#print axioms CF.P01.sharpScalarConstant_strict_lt_two
