import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.FullFiniteSecondMomentEnvelope

/-!
# A reusable finite upper-envelope interface for the AP second moment

This file packages the already-proved four-support estimate as a named
function. It makes no unproved asymptotic assertion: subsequent modules may
bound each of its four explicit summands under a cutoff regime.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The finite second-moment envelope, with all four exact sampling factors. -/
def apSecondMomentFiniteEnvelope (C K : ℕ) : ℝ :=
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
      ((K : ℝ) / (C : ℝ)) ^ 2)

/-- The exact benchmark second moment lies below the packaged envelope. -/
theorem benchmarkAPSecondMoment_le_finiteEnvelope {C K : ℕ}
    (hCK : C ≤ K) (hC : 0 < C) :
    benchmarkAPSecondMoment C K ≤ apSecondMomentFiniteEnvelope C K := by
  exact benchmarkAPSecondMoment_full_finite_bound hCK hC

/-- Any independently established bound on the explicit envelope transfers
    to the AP second moment. This is the interface for the asymptotic stage. -/
theorem benchmarkAPSecondMoment_le_of_finiteEnvelope_le
    {C K : ℕ} {B : ℝ} (hCK : C ≤ K) (hC : 0 < C)
    (hB : apSecondMomentFiniteEnvelope C K ≤ B) :
    benchmarkAPSecondMoment C K ≤ B :=
  (benchmarkAPSecondMoment_le_finiteEnvelope hCK hC).trans hB

end
end NRRGProportionalCutoff
