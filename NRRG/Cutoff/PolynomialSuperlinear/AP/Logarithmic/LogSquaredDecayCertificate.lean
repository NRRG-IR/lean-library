import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogSquaredPowerEnvelope

/-!
# Pointwise logarithmic decay certificate

This module turns the squared fractional-power envelope into an explicit
negative-power majorant. The analytic limit is handled in the next module.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The logarithmic envelope divided by its positive power budget is bounded
by a constant times a strictly decaying reciprocal power. -/
theorem ap_log_squared_decay_certificate (p x : ℝ)
    (hp : 1 < p) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 2 / x ^ (apSecondMomentGapMargin p) ≤
      (1 + 1 / apLogFactorExponent p) ^ 2 /
        x ^ (apLogRemainderExponent p) := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpow : 0 < x ^ (apSecondMomentGapMargin p) :=
    Real.rpow_pos_of_pos hxpos _
  have hrem : 0 < x ^ (apLogRemainderExponent p) :=
    Real.rpow_pos_of_pos hxpos _
  have hbound := ap_one_add_log_sq_le_budget p x hp hx
  have hbudget := apLogPowerBudget p
  have hsplit : x ^ (apSecondMomentGapMargin p) =
      (x ^ (apLogFactorExponent p)) ^ 2 *
        x ^ (apLogRemainderExponent p) := by
    rw [← hbudget, Real.rpow_add hxpos]
    congr 1
    rw [show (2 : ℝ) * apLogFactorExponent p =
      apLogFactorExponent p * (2 : ℝ) by ring, Real.rpow_mul hxpos.le]
    norm_num
  rw [hsplit]
  have hfactor : 0 < (x ^ apLogFactorExponent p) ^ 2 := by positivity
  apply (div_le_div_iff₀ (mul_pos hfactor hrem) hrem).2
  nlinarith [sq_nonneg (1 + 1 / apLogFactorExponent p)]

end
end NRRGProportionalCutoff
