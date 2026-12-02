import NRRG.Cutoff.PolynomialSuperlinear.AP.Sampling.DenominatorPositivity
import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.CoefficientExact
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.LogEnvelope

/-!
# Explicit cutoff-only logarithmic bound for the two-support AP envelope

Combines the proved exact two-rank sampling coefficient inequality with
harmonic logarithmic growth. No asymptotic assumption is required.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The two-support coefficient is at most the squared cutoff ratio. -/
theorem ap_two_sampling_coefficient_le_ratio (C K : ℕ)
    (hC : 0 < C) (hK : 2 ≤ K) :
    (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) ≤
      (C : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
  exact apTwoRankMomentCoefficient_le_cutoff C K hC hK

/-- The logarithmic two-support AP envelope depends only on the cutoff. -/
theorem apSecondMomentEnvelopeTwo_le_log_cutoff (C K : ℕ)
    (hC : 0 < C) (hK : 2 ≤ K) :
    apSecondMomentEnvelopeTwo C K ≤
      7 * (1 + Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ 2 := by
  have hlog := apSecondMomentEnvelopeTwo_le_log C K (by omega)
  have hcoeff := ap_two_sampling_coefficient_le_ratio C K hC hK
  have hfactor : 0 ≤ (7 / (C : ℝ) ^ 2) *
      (1 + Real.log (K : ℝ)) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcoeff hfactor
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hCne : (C : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hCpos)
  have hKne : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hKpos)
  calc
    apSecondMomentEnvelopeTwo C K ≤
        (((C + 1).choose 3 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
          ((7 / (C : ℝ) ^ 2) * (1 + Real.log (K : ℝ)) ^ 2) := hlog
    _ ≤ ((C : ℝ) ^ 2 / (K : ℝ) ^ 2) *
          ((7 / (C : ℝ) ^ 2) * (1 + Real.log (K : ℝ)) ^ 2) := hmul
    _ = 7 * (1 + Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ 2 := by
      field_simp

end
end NRRGProportionalCutoff
