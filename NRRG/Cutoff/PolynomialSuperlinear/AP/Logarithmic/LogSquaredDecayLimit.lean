import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogSquaredDecayCertificate

/-!
# Vanishing logarithmic envelope at infinity

A squeeze argument using the pointwise decay certificate.  No axioms or sorry.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The normalized squared logarithmic envelope vanishes for every
strictly superlinear exponent. -/
theorem ap_log_squared_decay_tendsto (p : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun x : ℝ => (1 + Real.log x) ^ 2 /
        x ^ (apSecondMomentGapMargin p))
      Filter.atTop (nhds 0) := by
  have hη : 0 < apLogRemainderExponent p :=
    apLogRemainderExponent_pos p hp
  have hpower : Filter.Tendsto
      (fun x : ℝ => (x ^ (apLogRemainderExponent p))⁻¹)
      Filter.atTop (nhds 0) := by
    have hpospower : Filter.Tendsto
        (fun x : ℝ => x ^ (apLogRemainderExponent p))
        Filter.atTop Filter.atTop := by
      exact tendsto_rpow_atTop hη
    have hinv := hpospower.inv_tendsto_atTop
    exact hinv
  have hupper : Filter.Tendsto
      (fun x : ℝ =>
        (1 + 1 / apLogFactorExponent p) ^ 2 *
          (x ^ (apLogRemainderExponent p))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hpower)
  have hnonneg : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ (1 + Real.log x) ^ 2 /
        x ^ (apSecondMomentGapMargin p) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
    exact div_nonneg (sq_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hxpos _))
  have hle : ∀ᶠ x : ℝ in Filter.atTop,
      (1 + Real.log x) ^ 2 / x ^ (apSecondMomentGapMargin p) ≤
        (1 + 1 / apLogFactorExponent p) ^ 2 *
          (x ^ (apLogRemainderExponent p))⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
    have hcert := ap_log_squared_decay_certificate p x hp hx
    simpa only [div_eq_mul_inv] using hcert
  exact Filter.Tendsto.squeeze' tendsto_const_nhds hupper hnonneg hle

end
end NRRGProportionalCutoff
