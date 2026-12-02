import NRRG.Cutoff.PolynomialSuperlinear.AP.Sampling.CoefficientCertificates

/-!
# Positive denominators for AP support sampling

The cross-multiplication certificates from the preceding module can be
applied without separate denominator assumptions once the cutoff contains
at least the support cardinality. No asymptotic estimate is assumed.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Positive real denominator of a support sampling coefficient. -/
theorem ap_sampling_denominator_pos (C K d : ℕ) (hd : d ≤ K) :
    0 < ((C : ℝ) + 1) * (K.choose d : ℝ) := by
  have hchoose : 0 < K.choose d := Nat.choose_pos hd
  have hchooseReal : (0 : ℝ) < (K.choose d : ℝ) := by exact_mod_cast hchoose
  have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  exact mul_pos hC hchooseReal

/-- A two-support certificate requires only `2 ≤ K`. -/
theorem ap_two_sampling_le_of_polynomial_certificate (C K : ℕ)
    (hK : 2 ≤ K) (B : ℝ)
    (hcertificate : ((C + 1).choose 3 : ℝ) ≤
      B * (((C : ℝ) + 1) * (K.choose 2 : ℝ))) :
    (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) ≤ B := by
  exact ap_two_sampling_le_of_certificate C K
    (ap_sampling_denominator_pos C K 2 hK) B hcertificate

/-- A three-support certificate requires only `3 ≤ K`. -/
theorem ap_three_sampling_le_of_polynomial_certificate (C K : ℕ)
    (hK : 3 ≤ K) (B : ℝ)
    (hcertificate : ((C + 1).choose 4 : ℝ) ≤
      B * (((C : ℝ) + 1) * (K.choose 3 : ℝ))) :
    apThreeRankSamplingCoefficient C K ≤ B := by
  exact ap_three_sampling_le_of_certificate C K
    (ap_sampling_denominator_pos C K 3 hK) B hcertificate

/-- A four-support certificate requires only `4 ≤ K`. -/
theorem ap_four_sampling_le_of_polynomial_certificate (C K : ℕ)
    (hK : 4 ≤ K) (B : ℝ)
    (hcertificate : ((C + 1).choose 5 : ℝ) ≤
      B * (((C : ℝ) + 1) * (K.choose 4 : ℝ))) :
    (((C + 1).choose 5 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 4 : ℝ))) ≤ B := by
  exact ap_four_sampling_le_of_certificate C K
    (ap_sampling_denominator_pos C K 4 hK) B hcertificate

end
end NRRGProportionalCutoff
