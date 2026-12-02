import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.WeightedYoung

/-!
# Polynomial risk convergence from weighted conditional Young inequalities

This module discharges the eventual Young-sandwich hypothesis in
`polynomial_normalized_risk_tendsto_of_principal` using finite nonnegative
hit-count weights. The AP moment identification and principal NRRG moment
convergence remain explicit assumptions.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Normalized principal NRRG second moment under finite hit-count weights. -/
def polynomialWeightedPrincipalMoment
    (p : ℝ) (s : ℕ → ℝ) (weights : ℕ → ℕ → ℝ) (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    hitCountMixture C (Nat.ceil ((C : ℝ) ^ p)) (s C) (weights C)
      (fun m => maskMean (Nat.ceil ((C : ℝ) ^ p)) m
        (fun R => (nrrg C (s C) R) ^ 2))

/-- Normalized squared error under the same weighted hit-count model. -/
def polynomialWeightedRisk
    (p : ℝ) (s : ℕ → ℝ) (weights : ℕ → ℕ → ℝ) (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    hitCountMixture C (Nat.ceil ((C : ℝ) ^ p)) (s C) (weights C)
      (fun m => maskMean (Nat.ceil ((C : ℝ) ^ p)) m
        (fun R => (nrrg C (s C) R - ap C R) ^ 2))

/-- The finite weighted Young bounds supply the eventual sandwich needed
for polynomial risk transfer. -/
theorem polynomial_weighted_risk_tendsto_of_principal
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (weights : ℕ → ℕ → ℝ) (L : ℝ)
    (hw : ∀ C m, 0 ≤ weights C m)
    (hAP : ∀ (C : ℕ),
      (C : ℝ) ^ (p - 1 / p) *
        hitCountMixture C (Nat.ceil ((C : ℝ) ^ p)) (s C) (weights C)
          (fun m => maskMean (Nat.ceil ((C : ℝ) ^ p)) m
            (fun R => (ap C R) ^ 2)) = polynomialNormalizedAPMoment p C)
    (hN : Filter.Tendsto (polynomialWeightedPrincipalMoment p s weights)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (polynomialWeightedRisk p s weights)
      Filter.atTop (nhds L) := by
  apply polynomial_normalized_risk_tendsto_of_principal p hp
    (polynomialWeightedPrincipalMoment p s weights)
    (polynomialWeightedRisk p s weights) L
  · filter_upwards [] with C
    simpa only [polynomialWeightedPrincipalMoment, polynomialWeightedRisk] using
      polynomial_weighted_young_sandwich p s weights hw hAP C
  · exact hN

end
end NRRGProportionalCutoff
