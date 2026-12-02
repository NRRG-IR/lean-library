import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.EnvelopeComponents

/-!
# Nonnegativity and component domination for the AP second-moment envelope

These finite lemmas allow asymptotic arguments to work componentwise:
each summand is nonnegative, and each is bounded by the full envelope.
No cutoff asymptotics are assumed.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

private theorem rank_reciprocal_nonneg (C K : ℕ) (r : Fin K) :
    0 ≤ (1 / ((C : ℝ) * rank r)) := by
  unfold rank
  positivity

private theorem rank_reciprocal_sum_nonneg (C K : ℕ) :
    0 ≤ ∑ r : Fin K, 1 / ((C : ℝ) * rank r) := by
  apply Finset.sum_nonneg
  intro r _
  exact rank_reciprocal_nonneg C K r

theorem apSecondMomentEnvelopeOne_nonneg (C K : ℕ) :
    0 ≤ apSecondMomentEnvelopeOne C K := by
  unfold apSecondMomentEnvelopeOne
  positivity

theorem apSecondMomentEnvelopeTwo_nonneg (C K : ℕ) :
    0 ≤ apSecondMomentEnvelopeTwo C K := by
  unfold apSecondMomentEnvelopeTwo
  positivity

theorem apSecondMomentEnvelopeThree_nonneg (C K : ℕ) :
    0 ≤ apSecondMomentEnvelopeThree C K := by
  unfold apSecondMomentEnvelopeThree
  have hs := rank_reciprocal_sum_nonneg C K
  have hc := apThreeRankSamplingCoefficient_nonneg C K
  positivity

theorem apSecondMomentEnvelopeFour_nonneg (C K : ℕ) :
    0 ≤ apSecondMomentEnvelopeFour C K := by
  unfold apSecondMomentEnvelopeFour
  positivity

theorem apSecondMomentFiniteEnvelope_nonneg (C K : ℕ) :
    0 ≤ apSecondMomentFiniteEnvelope C K := by
  rw [apSecondMomentFiniteEnvelope_eq_components]
  have h₁ := apSecondMomentEnvelopeOne_nonneg C K
  have h₂ := apSecondMomentEnvelopeTwo_nonneg C K
  have h₃ := apSecondMomentEnvelopeThree_nonneg C K
  have h₄ := apSecondMomentEnvelopeFour_nonneg C K
  linarith

/-- Each of the four nonnegative summands is at most their sum. -/
theorem apSecondMomentEnvelopeOne_le_full (C K : ℕ) :
    apSecondMomentEnvelopeOne C K ≤ apSecondMomentFiniteEnvelope C K := by
  rw [apSecondMomentFiniteEnvelope_eq_components]
  have h₂ := apSecondMomentEnvelopeTwo_nonneg C K
  have h₃ := apSecondMomentEnvelopeThree_nonneg C K
  have h₄ := apSecondMomentEnvelopeFour_nonneg C K
  linarith

theorem apSecondMomentEnvelopeTwo_le_full (C K : ℕ) :
    apSecondMomentEnvelopeTwo C K ≤ apSecondMomentFiniteEnvelope C K := by
  rw [apSecondMomentFiniteEnvelope_eq_components]
  have h₁ := apSecondMomentEnvelopeOne_nonneg C K
  have h₃ := apSecondMomentEnvelopeThree_nonneg C K
  have h₄ := apSecondMomentEnvelopeFour_nonneg C K
  linarith

theorem apSecondMomentEnvelopeThree_le_full (C K : ℕ) :
    apSecondMomentEnvelopeThree C K ≤ apSecondMomentFiniteEnvelope C K := by
  rw [apSecondMomentFiniteEnvelope_eq_components]
  have h₁ := apSecondMomentEnvelopeOne_nonneg C K
  have h₂ := apSecondMomentEnvelopeTwo_nonneg C K
  have h₄ := apSecondMomentEnvelopeFour_nonneg C K
  linarith

theorem apSecondMomentEnvelopeFour_le_full (C K : ℕ) :
    apSecondMomentEnvelopeFour C K ≤ apSecondMomentFiniteEnvelope C K := by
  rw [apSecondMomentFiniteEnvelope_eq_components]
  have h₁ := apSecondMomentEnvelopeOne_nonneg C K
  have h₂ := apSecondMomentEnvelopeTwo_nonneg C K
  have h₃ := apSecondMomentEnvelopeThree_nonneg C K
  linarith

end
end NRRGProportionalCutoff
