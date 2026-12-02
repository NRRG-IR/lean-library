import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.SquaredRankBound

/-!
# Conditional AP second moment via finite-population harmonic variance

An exact finite-population variance reduction. This is a finite identity,
not the asymptotic AP-negligibility theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Replace the pairwise inclusion-probability sum by the squared harmonic
population mean and its finite-population variance. -/
theorem conditional_ap_square_le_harmonic_variance {C K m : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hm : m ≤ K) :
    maskMean K m (fun R => (ap C R) ^ 2) ≤
      (((m : ℝ) / C) ^ 2) *
        (((((m : ℝ) / K) * (∑ r : Fin K, 1 / rank r)) ^ 2) +
          ((m : ℝ) / K) * (1 - (m : ℝ) / K) *
            ((K : ℝ) / ((K : ℝ) - 1)) *
            ((∑ r : Fin K, (1 / rank r) ^ 2) -
              (∑ r : Fin K, 1 / rank r) ^ 2 / K)) := by
  have hbound := conditional_ap_square_le_harmonic_sample hC hm
  have hvariance := maskMean_weighted_variance_closed hk hm
    (fun r : Fin K => 1 / rank r)
  have hsquare := maskMean_weighted_square hm
    (fun r : Fin K => 1 / rank r)
  rw [hsquare] at hvariance
  have hidentity :
      (∑ r : Fin K, ∑ t : Fin K,
        ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
          (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) *
          ((1 / rank r) * (1 / rank t))) =
      ((((m : ℝ) / K) * (∑ r : Fin K, 1 / rank r)) ^ 2) +
        ((m : ℝ) / K) * (1 - (m : ℝ) / K) *
          ((K : ℝ) / ((K : ℝ) - 1)) *
          ((∑ r : Fin K, (1 / rank r) ^ 2) -
            (∑ r : Fin K, 1 / rank r) ^ 2 / K) := by
    linarith only [hvariance]
  rw [hidentity] at hbound
  exact hbound

end
end NRRGProportionalCutoff
