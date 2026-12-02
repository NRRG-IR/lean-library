import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogFractionalPowerEnvelope
import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogPowerMarginArithmetic

/-!
# Squared logarithmic envelope with an NRRG exponent budget

Pointwise estimates only. The limit at infinity is a separate analytic step.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Squaring the fractional-power envelope preserves the inequality for x ≥ 1. -/
theorem ap_one_add_log_sq_le_rpow_multiple_sq {x ε : ℝ}
    (hx : 1 ≤ x) (hε : 0 < ε) :
    (1 + Real.log x) ^ 2 ≤ ((1 + 1 / ε) * x ^ ε) ^ 2 := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hleft : 0 ≤ 1 + Real.log x := by linarith
  have hbound := ap_one_add_log_le_rpow_multiple hx hε
  nlinarith

/-- The squared logarithm is controlled by the power assigned to each
    logarithmic factor in the NRRG asymptotic budget. -/
theorem ap_one_add_log_sq_le_budget (p x : ℝ)
    (hp : 1 < p) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 2 ≤
      ((1 + 1 / apLogFactorExponent p) *
        x ^ apLogFactorExponent p) ^ 2 := by
  exact ap_one_add_log_sq_le_rpow_multiple_sq hx
    (apLogFactorExponent_pos p hp)

/-- The common margin is the sum of the two logarithmic allocations and
    the strictly positive residual decay exponent. -/
theorem ap_budget_exponent_decomposition (p : ℝ) (hp : 1 < p) :
    apSecondMomentGapMargin p =
      2 * apLogFactorExponent p + apLogRemainderExponent p ∧
      0 < apLogRemainderExponent p := by
  constructor
  · exact (apLogPowerBudget p).symm
  · exact apLogRemainderExponent_pos p hp

end
end NRRGProportionalCutoff
