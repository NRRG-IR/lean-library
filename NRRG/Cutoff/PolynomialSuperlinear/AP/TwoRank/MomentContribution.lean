import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.NormalizedHarmonic
import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.HockeyStick

/-!
# Two-rank contribution to the unconditional AP second moment

The deterministic two-rank support mass is multiplied by its exact
hockey-stick sampling coefficient. This module gives a finite bound,
without invoking asymptotics or assumptions on the cutoff growth.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The exact support-cardinality-two term in the unconditional
AP second-moment decomposition. -/
def apTwoRankMomentContribution (C K : ℕ) : ℝ :=
  (((C + 1).choose 3 : ℝ) /
    (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
      apSupportClassWeight C K 2

/-- The coefficient in the two-rank contribution is nonnegative. -/
theorem apTwoRankMomentCoefficient_nonneg (C K : ℕ) :
    0 ≤ (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) := by
  positivity

/-- Exact finite upper bound for the two-rank contribution. -/
theorem apTwoRankMomentContribution_harmonic_bound
    (C K : ℕ) (hC : 0 < C) :
    apTwoRankMomentContribution C K ≤
      (((C + 1).choose 3 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
        ((7 / (C : ℝ) ^ 2) *
          (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) ^ 2) := by
  unfold apTwoRankMomentContribution
  exact mul_le_mul_of_nonneg_left
    (apSupportClassWeight_two_normalized_harmonic C K hC)
    (apTwoRankMomentCoefficient_nonneg C K)

end
end NRRGProportionalCutoff
