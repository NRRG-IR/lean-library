import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.LogCutoffBound
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicNormalization
import NRRG.Cutoff.PolynomialSuperlinear.AP.Sampling.DenominatorPositivity

/-!
# Three-support logarithmic cutoff bound from a polynomial certificate

This module isolates the remaining combinatorial inequality for the
three-support sampling coefficient. It does not assume the certificate
unconditionally: the theorem explicitly requires it as a hypothesis.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- A polynomial cross-multiplication certificate implies the
three-support coefficient bound. -/
theorem ap_three_sampling_le_two_cubed_ratio_of_certificate
    (C K : ℕ) (hK : 3 ≤ K)
    (hcertificate :
      ((C + 1).choose 4 : ℝ) ≤
        (2 * (C : ℝ) ^ 3 / (K : ℝ) ^ 3) *
          (((C : ℝ) + 1) * (K.choose 3 : ℝ))) :
    apThreeRankSamplingCoefficient C K ≤
      2 * (C : ℝ) ^ 3 / (K : ℝ) ^ 3 := by
  exact ap_three_sampling_le_of_polynomial_certificate C K hK
    (2 * (C : ℝ) ^ 3 / (K : ℝ) ^ 3) hcertificate

/-- Given the explicit polynomial certificate, the three-support
logarithmic envelope has only one remaining factor of C/K². -/
theorem apSecondMomentEnvelopeThree_le_log_cutoff_of_certificate
    (C K : ℕ) (hC : 0 < C) (hK : 3 ≤ K)
    (hcertificate :
      ((C + 1).choose 4 : ℝ) ≤
        (2 * (C : ℝ) ^ 3 / (K : ℝ) ^ 3) *
          (((C : ℝ) + 1) * (K.choose 3 : ℝ))) :
    apSecondMomentEnvelopeThree C K ≤
      4 * (C : ℝ) * (4 + Real.log (K : ℝ)) / (K : ℝ) ^ 2 := by
  have hlog := apSecondMomentEnvelopeThree_le_log C K hC (by omega)
  have hcoef :=
    ap_three_sampling_le_two_cubed_ratio_of_certificate C K hK hcertificate
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hfactor : 0 ≤
      6 * (K : ℝ) / (C : ℝ) ^ 2 +
        2 * ((1 / (C : ℝ) * (1 + Real.log (K : ℝ))) *
          ((K : ℝ) / (C : ℝ))) := by
    have hlognon := apCutoff_one_add_log_nonneg K (by omega)
    positivity
  have hmul := mul_le_mul_of_nonneg_right hcoef hfactor
  calc
    apSecondMomentEnvelopeThree C K ≤
        apThreeRankSamplingCoefficient C K *
          (6 * (K : ℝ) / (C : ℝ) ^ 2 +
            2 * ((1 / (C : ℝ) * (1 + Real.log (K : ℝ))) *
              ((K : ℝ) / (C : ℝ)))) := hlog
    _ ≤ (2 * (C : ℝ) ^ 3 / (K : ℝ) ^ 3) *
          (6 * (K : ℝ) / (C : ℝ) ^ 2 +
            2 * ((1 / (C : ℝ) * (1 + Real.log (K : ℝ))) *
              ((K : ℝ) / (C : ℝ)))) := hmul
    _ = 4 * (C : ℝ) * (4 + Real.log (K : ℝ)) / (K : ℝ) ^ 2 := by
      field_simp; ring

end
end NRRGProportionalCutoff
