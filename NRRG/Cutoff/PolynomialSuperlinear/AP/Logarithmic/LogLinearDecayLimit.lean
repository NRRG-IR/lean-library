import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogSquaredDecayLimit

/-!
# Linear logarithmic decay from squared logarithmic decay

The already certified squared-logarithm limit also controls the singleton
contribution, without introducing a second analytic asymptotic argument.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The linear logarithmic envelope is bounded by the squared envelope
for every `x ≥ 1`. -/
theorem ap_log_linear_le_squared_ratio (p x : ℝ) (hx : 1 ≤ x) :
    (1 + Real.log x) / x ^ (apSecondMomentGapMargin p) ≤
      (1 + Real.log x) ^ 2 / x ^ (apSecondMomentGapMargin p) := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hbase : 0 ≤ 1 + Real.log x := by linarith
  have hsq : 1 + Real.log x ≤ (1 + Real.log x) ^ 2 := by
    nlinarith
  exact div_le_div_of_nonneg_right hsq
    (le_of_lt (Real.rpow_pos_of_pos (by linarith : 0 < x) _))

/-- The linear logarithmic factor also vanishes against the common
strictly positive exponent gap. -/
theorem ap_log_linear_decay_tendsto (p : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun x : ℝ => (1 + Real.log x) / x ^ (apSecondMomentGapMargin p))
      Filter.atTop (nhds 0) := by
  have hnonneg : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ (1 + Real.log x) / x ^ (apSecondMomentGapMargin p) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    exact div_nonneg (by linarith)
      (le_of_lt (Real.rpow_pos_of_pos (by linarith : 0 < x) _))
  have hle : ∀ᶠ x : ℝ in Filter.atTop,
      (1 + Real.log x) / x ^ (apSecondMomentGapMargin p) ≤
        (1 + Real.log x) ^ 2 / x ^ (apSecondMomentGapMargin p) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact ap_log_linear_le_squared_ratio p x hx
  exact Filter.Tendsto.squeeze' tendsto_const_nhds
    (ap_log_squared_decay_tendsto p hp) hnonneg hle

end
end NRRGProportionalCutoff
