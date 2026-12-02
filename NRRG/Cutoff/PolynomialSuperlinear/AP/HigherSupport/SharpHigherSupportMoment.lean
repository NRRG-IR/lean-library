import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.SharpMassEnvelope
import NRRG.Cutoff.PolynomialSuperlinear.AP.HigherSupport.ExplicitBound

/-!
# Sharper combined three- and four-rank AP second-moment envelope

The three-rank contribution uses the linear-plus-harmonic bound proved by
eliminating zero-weight orientations. The four-rank contribution retains its
previous unrestricted-square bound. This is a finite theorem; no asymptotic
claim is made here.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Exact compatibility of the support-moment notation with the three-rank
    sampling coefficient. -/
theorem apSupportMomentContribution_three_eq (C K : ℕ) :
    apSupportMomentContribution C K 3 =
      apThreeRankSamplingCoefficient C K * apSupportClassWeight C K 3 := by
  rfl

/-- The complete three-rank support contribution has the sharp
    linear-plus-harmonic envelope. -/
theorem apSupportMomentContribution_three_sharp (C K : ℕ)
    (hC : 0 < C) :
    apSupportMomentContribution C K 3 ≤
      apThreeRankSamplingCoefficient C K *
        (6 * (K : ℝ) / (C : ℝ) ^ 2 +
          2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
            ((K : ℝ) / (C : ℝ)))) := by
  rw [apSupportMomentContribution_three_eq]
  exact apThreeRankMomentMass_le_linear_add_harmonic C K hC

/-- Combined sharp three-rank and unrestricted four-rank finite bound. -/
theorem apHigherSupportMomentContribution_sharp (C K : ℕ)
    (hC : 0 < C) :
    apSupportMomentContribution C K 3 +
        apSupportMomentContribution C K 4 ≤
      apThreeRankSamplingCoefficient C K *
        (6 * (K : ℝ) / (C : ℝ) ^ 2 +
          2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
            ((K : ℝ) / (C : ℝ)))) +
      (((C + 1).choose 5 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 4 : ℝ))) *
        ((K : ℝ) / (C : ℝ)) ^ 2 := by
  exact add_le_add
    (apSupportMomentContribution_three_sharp C K hC)
    (apFourRankMomentContribution_le_explicit C K hC)

end
end NRRGProportionalCutoff
