import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.LogEnvelope

/-!
# Complete logarithmic AP second-moment envelope

This module combines the proved logarithmic estimates for the two- and
three-support contributions with the unchanged one- and four-support terms.
It preserves the exact binomial sampling coefficients and makes no
unproved asymptotic claim.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The full finite logarithmic envelope, retaining exact coefficients. -/
def apSecondMomentFullLogEnvelope (C K : ℕ) : ℝ :=
  apSecondMomentEnvelopeOne C K +
  (((C + 1).choose 3 : ℝ) /
    (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
    ((7 / (C : ℝ) ^ 2) * (1 + Real.log (K : ℝ)) ^ 2) +
  apThreeRankSamplingCoefficient C K *
    (6 * (K : ℝ) / (C : ℝ) ^ 2 +
      2 * ((1 / (C : ℝ) * (1 + Real.log (K : ℝ))) *
        ((K : ℝ) / (C : ℝ)))) +
  apSecondMomentEnvelopeFour C K

/-- The finite four-support envelope is bounded by the logarithmic one. -/
theorem apSecondMomentFiniteEnvelope_le_fullLog (C K : ℕ)
    (hC : 0 < C) (hK : 1 ≤ K) :
    apSecondMomentFiniteEnvelope C K ≤
      apSecondMomentFullLogEnvelope C K := by
  rw [apSecondMomentFiniteEnvelope_eq_components]
  unfold apSecondMomentFullLogEnvelope
  have h₂ := apSecondMomentEnvelopeTwo_le_log C K hK
  have h₃ := apSecondMomentEnvelopeThree_le_log C K hC hK
  exact add_le_add (add_le_add (add_le_add (le_refl _) h₂) h₃) (le_refl _)

/-- Unconditional AP second-moment estimate with logarithmic harmonic terms. -/
theorem benchmarkAPSecondMoment_le_fullLogEnvelope (C K : ℕ)
    (hCK : C ≤ K) (hC : 0 < C) :
    benchmarkAPSecondMoment C K ≤
      apSecondMomentFullLogEnvelope C K := by
  have hK : 1 ≤ K := by omega
  exact (benchmarkAPSecondMoment_le_finiteEnvelope hCK hC).trans
    (apSecondMomentFiniteEnvelope_le_fullLog C K hC hK)

end
end NRRGProportionalCutoff
