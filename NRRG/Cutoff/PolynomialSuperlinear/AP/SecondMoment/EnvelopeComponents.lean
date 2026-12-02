import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.BoundInterface

/-!
# Four independently bounded components of the AP second-moment envelope

This module separates the previously established finite envelope into its
four support-cardinality summands. It provides a componentwise comparison
principle for later polynomial-cutoff asymptotics, without asserting any
unproved asymptotic estimate.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The singleton-support term of the finite AP second-moment envelope. -/
def apSecondMomentEnvelopeOne (C K : ℕ) : ℝ :=
  (((C + 1).choose 2 : ℝ) /
    (((C : ℝ) + 1) * (K.choose 1 : ℝ))) *
    (∑ r : Fin K, (1 / ((C : ℝ) * rank r)) ^ 2)

/-- The two-rank-support term of the finite AP second-moment envelope. -/
def apSecondMomentEnvelopeTwo (C K : ℕ) : ℝ :=
  (((C + 1).choose 3 : ℝ) /
    (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
    ((7 / (C : ℝ) ^ 2) *
      (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) ^ 2)

/-- The three-rank-support term of the finite AP second-moment envelope. -/
def apSecondMomentEnvelopeThree (C K : ℕ) : ℝ :=
  apThreeRankSamplingCoefficient C K *
    (6 * (K : ℝ) / (C : ℝ) ^ 2 +
      2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
        ((K : ℝ) / (C : ℝ))))

/-- The four-rank-support term of the finite AP second-moment envelope. -/
def apSecondMomentEnvelopeFour (C K : ℕ) : ℝ :=
  (((C + 1).choose 5 : ℝ) /
    (((C : ℝ) + 1) * (K.choose 4 : ℝ))) *
    ((K : ℝ) / (C : ℝ)) ^ 2

/-- Exact splitting of the finite envelope into its four components. -/
theorem apSecondMomentFiniteEnvelope_eq_components (C K : ℕ) :
    apSecondMomentFiniteEnvelope C K =
      apSecondMomentEnvelopeOne C K +
      apSecondMomentEnvelopeTwo C K +
      apSecondMomentEnvelopeThree C K +
      apSecondMomentEnvelopeFour C K := by
  unfold apSecondMomentFiniteEnvelope apSecondMomentEnvelopeOne
    apSecondMomentEnvelopeTwo apSecondMomentEnvelopeThree
    apSecondMomentEnvelopeFour
  ring

/-- Componentwise bounds combine into a bound on the finite envelope. -/
theorem apSecondMomentFiniteEnvelope_le_of_components
    {C K : ℕ} {B₁ B₂ B₃ B₄ : ℝ}
    (h₁ : apSecondMomentEnvelopeOne C K ≤ B₁)
    (h₂ : apSecondMomentEnvelopeTwo C K ≤ B₂)
    (h₃ : apSecondMomentEnvelopeThree C K ≤ B₃)
    (h₄ : apSecondMomentEnvelopeFour C K ≤ B₄) :
    apSecondMomentFiniteEnvelope C K ≤ B₁ + B₂ + B₃ + B₄ := by
  rw [apSecondMomentFiniteEnvelope_eq_components]
  exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄

/-- Componentwise estimates imply an unconditional AP second-moment bound. -/
theorem benchmarkAPSecondMoment_le_of_component_bounds
    {C K : ℕ} {B₁ B₂ B₃ B₄ : ℝ}
    (hCK : C ≤ K) (hC : 0 < C)
    (h₁ : apSecondMomentEnvelopeOne C K ≤ B₁)
    (h₂ : apSecondMomentEnvelopeTwo C K ≤ B₂)
    (h₃ : apSecondMomentEnvelopeThree C K ≤ B₃)
    (h₄ : apSecondMomentEnvelopeFour C K ≤ B₄) :
    benchmarkAPSecondMoment C K ≤ B₁ + B₂ + B₃ + B₄ := by
  exact benchmarkAPSecondMoment_le_of_finiteEnvelope_le hCK hC
    (apSecondMomentFiniteEnvelope_le_of_components h₁ h₂ h₃ h₄)

end
end NRRGProportionalCutoff
