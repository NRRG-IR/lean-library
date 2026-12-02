import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.EnvelopePositivity

/-!
# Harmonic normalization of the AP second-moment envelope

Extracts the common inverse-capacity factor from the rank sum.  This
is an exact finite identity and is useful before deriving logarithmic
harmonic bounds in the polynomial-cutoff regime.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The ordinary finite harmonic sum over the cutoff ranks. -/
def apCutoffHarmonic (K : ℕ) : ℝ :=
  ∑ r : Fin K, 1 / ((r.val : ℝ) + 1)

/-- The AP rank sum separates exactly into capacity and harmonic factors. -/
theorem ap_rank_reciprocal_sum_eq_harmonic (C K : ℕ) :
    (∑ r : Fin K, 1 / ((C : ℝ) * rank r)) =
      (1 / (C : ℝ)) * apCutoffHarmonic K := by
  unfold apCutoffHarmonic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold rank
  simp only [one_div, mul_inv_rev]
  ring

/-- The harmonic sum is nonnegative at every finite cutoff. -/
theorem apCutoffHarmonic_nonneg (K : ℕ) :
    0 ≤ apCutoffHarmonic K := by
  unfold apCutoffHarmonic
  apply Finset.sum_nonneg
  intro r _
  positivity

/-- The three-support envelope with its capacity factor exposed. -/
theorem apSecondMomentEnvelopeThree_harmonic (C K : ℕ) :
    apSecondMomentEnvelopeThree C K =
      apThreeRankSamplingCoefficient C K *
        (6 * (K : ℝ) / (C : ℝ) ^ 2 +
          2 * (((1 / (C : ℝ)) * apCutoffHarmonic K) *
            ((K : ℝ) / (C : ℝ)))) := by
  unfold apSecondMomentEnvelopeThree
  rw [ap_rank_reciprocal_sum_eq_harmonic]

end
end NRRGProportionalCutoff
