import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.CoefficientBound
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.LogCutoffCertificate

/-!
# Unconditional logarithmic cutoff bound for the three-rank AP contribution

The coefficient bound is now proved, so the previous conditional logarithmic
estimate can be applied without an external polynomial certificate.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The polynomial certificate follows from the unconditional coefficient bound. -/
theorem apThreeRankSamplingCoefficient_polynomial_certificate
    (C K : ℕ) (hK : 3 ≤ K) :
    ((C + 1).choose 4 : ℝ) ≤
      (2 * (C : ℝ) ^ 3 / (K : ℝ) ^ 3) *
        (((C : ℝ) + 1) * (K.choose 3 : ℝ)) := by
  have hden := ap_sampling_denominator_pos C K 3 hK
  have hcoef := apThreeRankSamplingCoefficient_le_two_cubed_ratio C K hK
  unfold apThreeRankSamplingCoefficient at hcoef
  exact (div_le_iff₀ hden).mp hcoef

/-- An unconditional logarithmic cutoff bound for the complete three-rank envelope. -/
theorem apSecondMomentEnvelopeThree_le_log_cutoff
    (C K : ℕ) (hC : 0 < C) (hK : 3 ≤ K) :
    apSecondMomentEnvelopeThree C K ≤
      4 * (C : ℝ) * (4 + Real.log (K : ℝ)) / (K : ℝ) ^ 2 := by
  exact apSecondMomentEnvelopeThree_le_log_cutoff_of_certificate
    C K hC hK (apThreeRankSamplingCoefficient_polynomial_certificate C K hK)

end
end NRRGProportionalCutoff
