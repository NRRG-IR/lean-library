import NRRG.Cutoff.PolynomialSuperlinear.AP.HigherSupport.SharpHigherSupportMoment
import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.MomentContribution
import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.SingletonOuterSum
import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.HockeyStick

/-!
# Full finite benchmark AP second-moment envelope

Combines all four support cardinalities, preserving their exact
hockey-stick sampling coefficients. No asymptotic claim is made.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Rewrite the exact hockey-stick identity as four contributions. -/
theorem benchmarkAPSecondMoment_four_contributions {C K : ℕ}
    (hCK : C ≤ K) :
    benchmarkAPSecondMoment C K =
      apSupportMomentContribution C K 1 +
      apSupportMomentContribution C K 2 +
      apSupportMomentContribution C K 3 +
      apSupportMomentContribution C K 4 := by
  rw [benchmarkAPSecondMoment_hockeyStick hCK]
  have hs : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hs]
  simp [apSupportMomentContribution, add_assoc]

/-- Exact singleton contribution in reciprocal-square form. -/
theorem apSupportMomentContribution_one_exact (C K : ℕ) :
    apSupportMomentContribution C K 1 =
      (((C + 1).choose 2 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 1 : ℝ))) *
      (∑ r : Fin K, (1 / ((C : ℝ) * rank r)) ^ 2) := by
  unfold apSupportMomentContribution
  rw [apSupportClassWeight_one_reciprocal_square]

/-- All four support classes, with the sharp three-rank envelope. -/
theorem benchmarkAPSecondMoment_full_finite_bound {C K : ℕ}
    (hCK : C ≤ K) (hC : 0 < C) :
    benchmarkAPSecondMoment C K ≤
      (((C + 1).choose 2 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 1 : ℝ))) *
        (∑ r : Fin K, (1 / ((C : ℝ) * rank r)) ^ 2) +
      (((C + 1).choose 3 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
        ((7 / (C : ℝ) ^ 2) *
          (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) ^ 2) +
      (apThreeRankSamplingCoefficient C K *
        (6 * (K : ℝ) / (C : ℝ) ^ 2 +
          2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
            ((K : ℝ) / (C : ℝ)))) +
      (((C + 1).choose 5 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 4 : ℝ))) *
        ((K : ℝ) / (C : ℝ)) ^ 2) := by
  rw [benchmarkAPSecondMoment_four_contributions hCK]
  rw [apSupportMomentContribution_one_exact]
  have htwo := apTwoRankMomentContribution_harmonic_bound C K hC
  have hhigh := apHigherSupportMomentContribution_sharp C K hC
  change apSupportMomentContribution C K 2 ≤ _ at htwo
  linarith

end
end NRRGProportionalCutoff
