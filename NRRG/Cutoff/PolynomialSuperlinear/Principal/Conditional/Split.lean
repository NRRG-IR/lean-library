import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.PairInclusion

/-!
# Conditional NRRG second moment with explicit diagonal correction

The two-point inclusion coefficient is replaced by a constant
(off-diagonal) coefficient plus a correction supported on equal ranks.
This is an exact finite identity; no limiting argument is used.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The conditional second moment, expressed as an explicit diagonal
correction plus a uniform two-point contribution. -/
theorem maskMean_nrrg_sq_pair_split (C K m : ℕ) (s : ℝ)
    (hm : m ≤ K) :
    maskMean K m (fun R => (nrrg C s R) ^ 2) =
      (∑ r : Fin K, ∑ t : Fin K,
        (((if r = t then
            (m : ℝ) / (K : ℝ) -
              (m.choose 2 : ℝ) / (K.choose 2 : ℝ)
           else 0) +
           (m.choose 2 : ℝ) / (K.choose 2 : ℝ)) *
          (rank r ^ (-s) * rank t ^ (-s)))) /
        (harmonic (min C K) s) ^ 2 := by
  rw [maskMean_nrrg_sq_choose C K m s hm]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  rw [pair_inclusion_coefficient_split K m r t]

end
end NRRGProportionalCutoff
