import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.GlobalLinearBound

/-!
# Three-rank descending interaction contribution to the AP second moment

The exact cardinality-three sampling coefficient is nonnegative.  Hence the
previously proved global linear estimate transfers directly to the descending
three-rank contribution of the unconditional AP second moment.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The cardinality-three sampling coefficient in the AP second moment. -/
def apThreeRankSamplingCoefficient (C K : ℕ) : ℝ :=
  ((C + 1).choose 4 : ℝ) /
    (((C : ℝ) + 1) * (K.choose 3 : ℝ))

/-- The descending component of the three-rank AP second-moment contribution. -/
def apThreeRankDescendingMomentContribution (C K : ℕ) : ℝ :=
  apThreeRankSamplingCoefficient C K *
    (∑ t ∈ apThreeRankDescendingInteractions K,
      apThreeRankProductWeight C t)

/-- The sampling coefficient is nonnegative, including at degenerate cutoffs. -/
theorem apThreeRankSamplingCoefficient_nonneg (C K : ℕ) :
    0 ≤ apThreeRankSamplingCoefficient C K := by
  unfold apThreeRankSamplingCoefficient
  positivity

/-- The descending three-rank contribution inherits the linear global bound. -/
theorem apThreeRankDescendingMomentContribution_le (C K : ℕ)
    (hC : 0 < C) :
    apThreeRankDescendingMomentContribution C K ≤
      apThreeRankSamplingCoefficient C K *
        (6 * (K : ℝ) / (C : ℝ) ^ 2) := by
  unfold apThreeRankDescendingMomentContribution
  exact mul_le_mul_of_nonneg_left
    (apThreeRank_product_global_le_six_div C K hC)
    (apThreeRankSamplingCoefficient_nonneg C K)

/-- Expanded finite bound in the exact combinatorial coefficient notation. -/
theorem apThreeRankDescendingMomentContribution_explicit (C K : ℕ)
    (hC : 0 < C) :
    apThreeRankDescendingMomentContribution C K ≤
      (((C + 1).choose 4 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 3 : ℝ))) *
        (6 * (K : ℝ) / (C : ℝ) ^ 2) := by
  exact apThreeRankDescendingMomentContribution_le C K hC

end
end NRRGProportionalCutoff
