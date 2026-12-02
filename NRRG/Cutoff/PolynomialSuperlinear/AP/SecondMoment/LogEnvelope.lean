import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicLogBound

/-!
# Logarithmic envelopes for two- and three-support AP second-moment terms

These estimates replace finite harmonic sums by `1 + log K`, retaining
exact binomial sampling coefficients. No asymptotic assertion is made here.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The logarithmic majorant is nonnegative for positive integer cutoffs. -/
theorem apCutoff_one_add_log_nonneg (K : ℕ) (hK : 1 ≤ K) :
    0 ≤ 1 + Real.log (K : ℝ) := by
  have hreal : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hreal
  linarith

/-- The two-support envelope is bounded by its logarithmic counterpart. -/
theorem apSecondMomentEnvelopeTwo_le_log (C K : ℕ) (hK : 1 ≤ K) :
    apSecondMomentEnvelopeTwo C K ≤
      (((C + 1).choose 3 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
        ((7 / (C : ℝ) ^ 2) * (1 + Real.log (K : ℝ)) ^ 2) := by
  have hh := apCutoffHarmonic_le_one_add_log K hK
  have hnon := apCutoffHarmonic_nonneg K
  have hlog := apCutoff_one_add_log_nonneg K hK
  have hsquare : (apCutoffHarmonic K) ^ 2 ≤
      (1 + Real.log (K : ℝ)) ^ 2 := by nlinarith
  have hfactor : 0 ≤ 7 / (C : ℝ) ^ 2 := by positivity
  have hcoef : 0 ≤ (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) := by positivity
  unfold apSecondMomentEnvelopeTwo
  change _ * ((7 / (C : ℝ) ^ 2) * (apCutoffHarmonic K) ^ 2) ≤ _
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsquare hfactor) hcoef

/-- The three-support envelope is bounded by its logarithmic counterpart. -/
theorem apSecondMomentEnvelopeThree_le_log (C K : ℕ)
    (hC : 0 < C) (hK : 1 ≤ K) :
    apSecondMomentEnvelopeThree C K ≤
      apThreeRankSamplingCoefficient C K *
        (6 * (K : ℝ) / (C : ℝ) ^ 2 +
          2 * ((1 / (C : ℝ) * (1 + Real.log (K : ℝ))) *
            ((K : ℝ) / (C : ℝ)))) := by
  rw [apSecondMomentEnvelopeThree_harmonic]
  have hh := apCutoffHarmonic_le_one_add_log K hK
  have hc : 0 ≤ 1 / (C : ℝ) := by positivity
  have hk : 0 ≤ (K : ℝ) / (C : ℝ) := by positivity
  have hcoef := apThreeRankSamplingCoefficient_nonneg C K
  have hprod :
      (1 / (C : ℝ) * apCutoffHarmonic K) * ((K : ℝ) / (C : ℝ)) ≤
      (1 / (C : ℝ) * (1 + Real.log (K : ℝ))) * ((K : ℝ) / (C : ℝ)) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh hc) hk
  apply mul_le_mul_of_nonneg_left _ hcoef
  linarith

end
end NRRGProportionalCutoff
