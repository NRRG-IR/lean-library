import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.ExplicitRegularization
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.Negligibility

/-!
# Polynomial-cutoff risk transfer from the NRRG second moment

This module instantiates the abstract regularized Young criterion with the
already established polynomial-cutoff AP second-moment negligibility theorem.
The eventual risk sandwich and convergence of the normalized principal moment
remain explicit hypotheses; neither is silently assumed.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The AP second moment normalized at the superlinear comparison scale. -/
def polynomialNormalizedAPMoment (p : ℝ) (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p))

/-- Nonnegativity of the normalized auxiliary moment holds at every capacity. -/
theorem polynomialNormalizedAPMoment_nonneg (p : ℝ) (C : ℕ) :
    0 ≤ polynomialNormalizedAPMoment p C := by
  unfold polynomialNormalizedAPMoment
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (benchmarkAPSecondMoment_nonneg C _)

/-- The normalized auxiliary moment vanishes for every superlinear exponent. -/
theorem polynomialNormalizedAPMoment_tendsto_zero (p : ℝ) (hp : 1 < p) :
    Filter.Tendsto (polynomialNormalizedAPMoment p)
      Filter.atTop (nhds 0) := by
  exact benchmarkAPSecondMoment_polynomial_normalized_tendsto_zero p hp

/-- Polynomial-cutoff risk transfer, conditional only on the finite Young
sandwich and convergence of the normalized NRRG second moment. -/
theorem polynomial_normalized_risk_tendsto_of_principal
    (p : ℝ) (hp : 1 < p) (N R : ℕ → ℝ) (L : ℝ)
    (hsandwich : ∀ᶠ C in Filter.atTop,
      (1 - Real.sqrt (polynomialNormalizedAPMoment p C +
          youngCapacityRegularizer C)) * N C +
        (1 - 1 / Real.sqrt (polynomialNormalizedAPMoment p C +
          youngCapacityRegularizer C)) * polynomialNormalizedAPMoment p C ≤ R C ∧
      R C ≤ (1 + Real.sqrt (polynomialNormalizedAPMoment p C +
          youngCapacityRegularizer C)) * N C +
        (1 + 1 / Real.sqrt (polynomialNormalizedAPMoment p C +
          youngCapacityRegularizer C)) * polynomialNormalizedAPMoment p C)
    (hN : Filter.Tendsto N Filter.atTop (nhds L)) :
    Filter.Tendsto R Filter.atTop (nhds L) := by
  exact risk_tendsto_of_explicit_regularized_young
    N (polynomialNormalizedAPMoment p) R L hsandwich hN
    (polynomialNormalizedAPMoment_nonneg p)
    (polynomialNormalizedAPMoment_tendsto_zero p hp)

end
end NRRGProportionalCutoff
