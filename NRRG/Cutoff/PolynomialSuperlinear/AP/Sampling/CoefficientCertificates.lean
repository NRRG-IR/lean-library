import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.FullLogEnvelope

/-!
# Cross-multiplication certificates for AP sampling coefficients

The sampling coefficients have nonnegative numerators and denominators.
For positive denominators, a proposed upper bound is certified by a
polynomial inequality, avoiding divisions in subsequent asymptotic proofs.
This module does not assume any unproved binomial estimate.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- A nonnegative quotient is bounded by `B` whenever its numerator is
bounded by `B` times its strictly positive denominator. -/
theorem ap_sampling_quotient_le_of_certificate
    (numerator denominator B : ℝ)
    (hden : 0 < denominator)
    (hcertificate : numerator ≤ B * denominator) :
    numerator / denominator ≤ B := by
  apply (div_le_iff₀ hden).2
  simpa [mul_comm] using hcertificate

/-- Certificate interface for the two-support sampling coefficient. -/
theorem ap_two_sampling_le_of_certificate (C K : ℕ)
    (hden : 0 < ((C : ℝ) + 1) * (K.choose 2 : ℝ))
    (B : ℝ)
    (hcertificate : ((C + 1).choose 3 : ℝ) ≤
      B * (((C : ℝ) + 1) * (K.choose 2 : ℝ))) :
    (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) ≤ B := by
  exact ap_sampling_quotient_le_of_certificate _ _ B hden hcertificate

/-- Certificate interface for the three-support sampling coefficient. -/
theorem ap_three_sampling_le_of_certificate (C K : ℕ)
    (hden : 0 < ((C : ℝ) + 1) * (K.choose 3 : ℝ))
    (B : ℝ)
    (hcertificate : ((C + 1).choose 4 : ℝ) ≤
      B * (((C : ℝ) + 1) * (K.choose 3 : ℝ))) :
    apThreeRankSamplingCoefficient C K ≤ B := by
  unfold apThreeRankSamplingCoefficient
  exact ap_sampling_quotient_le_of_certificate _ _ B hden hcertificate

/-- Certificate interface for the four-support sampling coefficient. -/
theorem ap_four_sampling_le_of_certificate (C K : ℕ)
    (hden : 0 < ((C : ℝ) + 1) * (K.choose 4 : ℝ))
    (B : ℝ)
    (hcertificate : ((C + 1).choose 5 : ℝ) ≤
      B * (((C : ℝ) + 1) * (K.choose 4 : ℝ))) :
    (((C + 1).choose 5 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 4 : ℝ))) ≤ B := by
  exact ap_sampling_quotient_le_of_certificate _ _ B hden hcertificate

end
end NRRGProportionalCutoff
