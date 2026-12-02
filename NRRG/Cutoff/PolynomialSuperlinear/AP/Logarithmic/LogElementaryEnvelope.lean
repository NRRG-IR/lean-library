import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogPowerMarginArithmetic

/-!
# Elementary logarithmic envelopes

These elementary estimates are a first analytic bridge from the formalized
positive exponent budget to logarithmic domination. The power-decay limit
is not claimed in this module.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The basic logarithmic bound, obtained from `1 + t ≤ exp t`. -/
theorem ap_log_le_sub_one {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x - 1 := by
  have he := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at he
  linarith

/-- On the positive half-line, `1 + log x` never exceeds `x`. -/
theorem ap_one_add_log_le {x : ℝ} (hx : 0 < x) :
    1 + Real.log x ≤ x := by
  have h := ap_log_le_sub_one hx
  linarith

/-- For cutoffs at least one, the shifted logarithm is nonnegative. -/
theorem ap_one_add_log_nonneg {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ 1 + Real.log x := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  linarith

/-- A squared elementary envelope for the logarithmic factor. -/
theorem ap_one_add_log_sq_le {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 2 ≤ x ^ 2 := by
  have hpos : 0 ≤ 1 + Real.log x := ap_one_add_log_nonneg hx
  have hupper : 1 + Real.log x ≤ x := ap_one_add_log_le (by linarith : 0 < x)
  nlinarith

end
end NRRGProportionalCutoff
