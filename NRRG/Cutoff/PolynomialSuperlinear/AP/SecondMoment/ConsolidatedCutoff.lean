import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.LogCutoffBound
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.LogCutoffUnconditional
import NRRG.Cutoff.PolynomialSuperlinear.AP.FourRank.LogCutoffUnconditional

/-!
# Consolidated unconditional finite AP second-moment cutoff estimate

The four support-cardinality envelopes are assembled without an additional
sampling-coefficient certificate. The singleton term is retained exactly.
No sorry or new axioms.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- All non-singleton support contributions admit explicit logarithmic and
polynomial cutoff bounds. -/
theorem apSecondMomentFiniteEnvelope_le_consolidated_cutoff
    (C K : ℕ) (hC : 0 < C) (hK : 4 ≤ K) :
    apSecondMomentFiniteEnvelope C K ≤
      apSecondMomentEnvelopeOne C K +
        7 * (1 + Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ 2 +
        4 * (C : ℝ) * (4 + Real.log (K : ℝ)) / (K : ℝ) ^ 2 +
        (16 / 5 : ℝ) * (C : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
  exact apSecondMomentFiniteEnvelope_le_of_components
    (le_refl _)
    (apSecondMomentEnvelopeTwo_le_log_cutoff C K hC (by omega))
    (apSecondMomentEnvelopeThree_le_log_cutoff C K hC (by omega))
    (apSecondMomentEnvelopeFour_le_quadratic_cutoff C K hC hK)

/-- Unconditional full AP second-moment estimate for a cutoff of at least four. -/
theorem benchmarkAPSecondMoment_le_consolidated_cutoff
    (C K : ℕ) (hCK : C ≤ K) (hC : 0 < C) (hK : 4 ≤ K) :
    benchmarkAPSecondMoment C K ≤
      apSecondMomentEnvelopeOne C K +
        7 * (1 + Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ 2 +
        4 * (C : ℝ) * (4 + Real.log (K : ℝ)) / (K : ℝ) ^ 2 +
        (16 / 5 : ℝ) * (C : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
  exact benchmarkAPSecondMoment_le_of_component_bounds hCK hC
    (le_refl _)
    (apSecondMomentEnvelopeTwo_le_log_cutoff C K hC (by omega))
    (apSecondMomentEnvelopeThree_le_log_cutoff C K hC (by omega))
    (apSecondMomentEnvelopeFour_le_quadratic_cutoff C K hC hK)

end
end NRRGProportionalCutoff
