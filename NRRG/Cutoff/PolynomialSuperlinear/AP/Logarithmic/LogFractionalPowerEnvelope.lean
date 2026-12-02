import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogElementaryEnvelope

/-!
# Fractional-power envelope for logarithms

This module proves a parameterized pointwise bound without assuming any
asymptotic limit. It is the next bridge toward log/power domination.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- For every positive exponent, the logarithm is bounded by a fractional
power with an explicit coefficient. -/
theorem ap_log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hpow : 0 < x ^ ε := Real.rpow_pos_of_pos hx ε
  have hlog : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
    ap_log_le_sub_one hpow
  rw [Real.log_rpow hx] at hlog
  apply (le_div_iff₀ hε).2
  nlinarith

/-- A bound for the shifted logarithm valid for every positive exponent. -/
theorem ap_one_add_log_le_one_add_rpow_div {x ε : ℝ}
    (hx : 0 < x) (hε : 0 < ε) :
    1 + Real.log x ≤ 1 + x ^ ε / ε := by
  have h := ap_log_le_rpow_div hx hε
  linarith

/-- For x at least one, the shifted logarithm is bounded by a constant
multiple of any positive fractional power. -/
theorem ap_one_add_log_le_rpow_multiple {x ε : ℝ}
    (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have hxpos : 0 < x := by linarith
  have hpow : 1 ≤ x ^ ε := by
    exact Real.one_le_rpow hx hε.le
  have hlog := ap_log_le_rpow_div hxpos hε
  calc
    1 + Real.log x ≤ 1 + x ^ ε / ε := by linarith
    _ ≤ (1 + 1 / ε) * x ^ ε := by
      calc
        1 + x ^ ε / ε ≤ x ^ ε + x ^ ε / ε :=
          by linarith [hpow]
        _ = (1 + 1 / ε) * x ^ ε := by ring

end
end NRRGProportionalCutoff
