import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DescendingMomentContribution
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalAggregate

/-!
# Three-rank diagonal contribution to the unconditional AP second moment

The two diagonal/off-diagonal support orientations are bounded by the
previously established harmonic envelope.  This is a separate component
from the descending/off-diagonal interactions; no equality between those
interactions and the full off-diagonal support class is assumed.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The combined diagonal part of the cardinality-three AP moment. -/
def apThreeRankDiagonalMomentContribution (C K : ℕ) : ℝ :=
  apThreeRankSamplingCoefficient C K *
    (apThreeRankFirstDiagonalMass C K +
      apThreeRankSecondDiagonalMass C K)

/-- The diagonal contribution inherits the finite harmonic estimate. -/
theorem apThreeRankDiagonalMomentContribution_le (C K : ℕ)
    (hC : 0 < C) :
    apThreeRankDiagonalMomentContribution C K ≤
      apThreeRankSamplingCoefficient C K *
        (2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
          ((K : ℝ) / (C : ℝ)))) := by
  unfold apThreeRankDiagonalMomentContribution
  exact mul_le_mul_of_nonneg_left
    (apThreeRank_diagonal_sum_harmonic_bound C K hC)
    (apThreeRankSamplingCoefficient_nonneg C K)

/-- Exact decomposition of the entire cardinality-three moment mass. -/
theorem apThreeRankMomentMass_partition (C K : ℕ) :
    apThreeRankSamplingCoefficient C K * apSupportClassWeight C K 3 =
      apThreeRankDiagonalMomentContribution C K +
        apThreeRankSamplingCoefficient C K *
          apThreeRankBothOffDiagonalMass C K := by
  rw [apThreeRankMass_exact_partition]
  unfold apThreeRankDiagonalMomentContribution
  ring

/-- The full cardinality-three moment is reduced to the off-diagonal
mass plus an explicit diagonal harmonic envelope. -/
theorem apThreeRankMomentMass_le_offdiagonal_add_harmonic
    (C K : ℕ) (hC : 0 < C) :
    apThreeRankSamplingCoefficient C K * apSupportClassWeight C K 3 ≤
      apThreeRankSamplingCoefficient C K *
        (apThreeRankBothOffDiagonalMass C K +
          2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
            ((K : ℝ) / (C : ℝ)))) := by
  exact mul_le_mul_of_nonneg_left
    (apThreeRankMass_le_offdiagonal_add_harmonic C K hC)
    (apThreeRankSamplingCoefficient_nonneg C K)

end
end NRRGProportionalCutoff
