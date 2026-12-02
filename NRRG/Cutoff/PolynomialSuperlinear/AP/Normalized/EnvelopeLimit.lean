import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.ActualGapLogDecay
import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.Feasibility

/-!
# Vanishing normalized polynomial-cutoff envelope

The two actual-gap logarithmic limits imply that the explicit
capacity-only envelope vanishes after normalization at the
superlinear AP comparison scale.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The normalized singleton and higher-support logarithmic envelope
vanishes at infinity for every superlinear exponent. -/
theorem ap_normalized_log_envelope_tendsto (p : ℝ) (hp : 1 < p) :
    Filter.Tendsto
      (fun x : ℝ =>
        ((1 + Real.log 2 + p) / 2) *
            ((1 + Real.log x) / x ^ ((p + 1) - (p - 1 / p))) +
          (30 * (1 + Real.log 2 + p) ^ 2) *
            ((1 + Real.log x) ^ 2 /
              x ^ ((2 * p - 2) - (p - 1 / p))))
      Filter.atTop (nhds 0) := by
  have hsingle :=
    (ap_singleton_actual_gap_log_tendsto p hp).const_mul
      ((1 + Real.log 2 + p) / 2)
  have hquad :=
    (ap_fourRank_actual_gap_log_squared_tendsto p hp).const_mul
      (30 * (1 + Real.log 2 + p) ^ 2)
  convert hsingle.add hquad using 1; simp

end
end NRRGProportionalCutoff
