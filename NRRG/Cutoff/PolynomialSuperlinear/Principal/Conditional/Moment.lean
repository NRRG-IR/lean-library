import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.OffDiagonal

/-!
# Exact conditional second moment of the NRRG principal score

This module specializes the already established finite-mask second-moment
identity to reciprocal-rank weights. The result is valid for every real
exponent and every feasible fixed hit count, without asymptotic assumptions.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Exact conditional second moment, expressed using the probabilities
of simultaneous inclusion of an ordered pair of ranks. -/
theorem maskMean_nrrg_sq_choose (C K m : ℕ) (s : ℝ) (hm : m ≤ K) :
    maskMean K m (fun R => (nrrg C s R) ^ 2) =
      (∑ r : Fin K, ∑ t : Fin K,
        ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
          (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) *
          (rank r ^ (-s) * rank t ^ (-s))) /
        (harmonic (min C K) s) ^ 2 := by
  classical
  have hrewrite :
      (fun R : Finset (Fin K) => (nrrg C s R) ^ 2) =
        (fun R => (∑ r ∈ R, rank r ^ (-s)) ^ 2 *
          ((harmonic (min C K) s) ^ 2)⁻¹) := by
    funext R
    simp only [nrrg, div_eq_mul_inv, mul_pow, inv_pow]
  rw [hrewrite, maskMean_mul_const]
  rw [maskMean_weighted_square hm (fun r => rank r ^ (-s))]
  rw [div_eq_mul_inv]

end
end NRRGProportionalCutoff
