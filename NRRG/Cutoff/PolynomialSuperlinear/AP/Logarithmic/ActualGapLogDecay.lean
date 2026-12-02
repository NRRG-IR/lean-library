import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogLinearDecayLimit
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.AsymptoticGapMargins

/-!
# Logarithmic decay at the actual AP second-moment exponent gaps

The common positive margin bounds both the singleton and four-rank gaps.
The two already established logarithmic limits therefore transfer to the
actual exponents by eventual comparison.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Increasing the denominator exponent on `x ≥ 1` decreases a
nonnegative logarithmic ratio. -/
theorem ap_log_ratio_exponent_antitone
    (x a b : ℝ) (hx : 1 ≤ x) (hab : a ≤ b) (n : ℕ) :
    (1 + Real.log x) ^ n / x ^ b ≤
      (1 + Real.log x) ^ n / x ^ a := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpow : x ^ a ≤ x ^ b :=
    Real.rpow_le_rpow_of_exponent_le hx hab
  have ha : 0 < x ^ a := Real.rpow_pos_of_pos hxpos _
  have hb : 0 < x ^ b := Real.rpow_pos_of_pos hxpos _
  have hn : 0 ≤ (1 + Real.log x) ^ n := by
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    positivity
  apply (div_le_div_iff₀ hb ha).2
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hpow)]

/-- The singleton logarithmic ratio vanishes at its exact exponent gap. -/
theorem ap_singleton_actual_gap_log_tendsto (p : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun x : ℝ => (1 + Real.log x) /
        x ^ ((p + 1) - (p - 1 / p)))
      Filter.atTop (nhds 0) := by
  have hnonneg : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ (1 + Real.log x) /
        x ^ ((p + 1) - (p - 1 / p)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    exact div_nonneg (by linarith)
      (le_of_lt (Real.rpow_pos_of_pos (by linarith : 0 < x) _))
  have hle : ∀ᶠ x : ℝ in Filter.atTop,
      (1 + Real.log x) / x ^ ((p + 1) - (p - 1 / p)) ≤
        (1 + Real.log x) / x ^ (apSecondMomentGapMargin p) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    simpa using ap_log_ratio_exponent_antitone x
      (apSecondMomentGapMargin p) ((p + 1) - (p - 1 / p)) hx
      (apSecondMomentGapMargin_le_singleton p hp) 1
  exact Filter.Tendsto.squeeze' tendsto_const_nhds
    (ap_log_linear_decay_tendsto p hp) hnonneg hle

/-- The squared logarithmic ratio vanishes at the four-rank exponent gap. -/
theorem ap_fourRank_actual_gap_log_squared_tendsto (p : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun x : ℝ => (1 + Real.log x) ^ 2 /
        x ^ ((2 * p - 2) - (p - 1 / p)))
      Filter.atTop (nhds 0) := by
  have hnonneg : ∀ᶠ x : ℝ in Filter.atTop,
      0 ≤ (1 + Real.log x) ^ 2 /
        x ^ ((2 * p - 2) - (p - 1 / p)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (sq_nonneg _)
      (le_of_lt (Real.rpow_pos_of_pos (by linarith : 0 < x) _))
  have hle : ∀ᶠ x : ℝ in Filter.atTop,
      (1 + Real.log x) ^ 2 / x ^ ((2 * p - 2) - (p - 1 / p)) ≤
        (1 + Real.log x) ^ 2 / x ^ (apSecondMomentGapMargin p) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact ap_log_ratio_exponent_antitone x
      (apSecondMomentGapMargin p) ((2 * p - 2) - (p - 1 / p)) hx
      (apSecondMomentGapMargin_le_fourRank p hp) 2
  exact Filter.Tendsto.squeeze' tendsto_const_nhds
    (ap_log_squared_decay_tendsto p hp) hnonneg hle

end
end NRRGProportionalCutoff
