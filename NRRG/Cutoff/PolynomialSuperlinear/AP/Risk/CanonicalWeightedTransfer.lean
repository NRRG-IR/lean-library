import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.WeightIdentificationExact

/-!
# Canonical benchmark-weight risk transfer

The exact AP-moment identification is only eventually valid for the
polynomial cutoff. This module applies the finite weighted Young sandwich
pointwise on that eventual set and then transfers convergence of the
principal NRRG second moment to the squared-error risk.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The canonical benchmark-weight principal moment converging implies
convergence of the corresponding normalized squared-error risk.
No global AP identification hypothesis is required. -/
theorem polynomial_canonical_weighted_risk_tendsto_of_principal
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (L : ℝ)
    (hN : Filter.Tendsto
      (polynomialWeightedPrincipalMoment p s benchmarkHitCountWeights)
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (polynomialWeightedRisk p s benchmarkHitCountWeights)
      Filter.atTop (nhds L) := by
  apply polynomial_normalized_risk_tendsto_of_principal p hp
    (polynomialWeightedPrincipalMoment p s benchmarkHitCountWeights)
    (polynomialWeightedRisk p s benchmarkHitCountWeights) L
  · filter_upwards
      [polynomial_benchmarkHitCountWeights_AP_identification p hp s]
      with C hAP
    have hpos : 0 < Real.sqrt
        (polynomialNormalizedAPMoment p C + youngCapacityRegularizer C) := by
      apply Real.sqrt_pos.2
      have ha := polynomialNormalizedAPMoment_nonneg p C
      have hd := youngCapacityRegularizer_pos C
      linarith
    have h := weighted_young_sandwich C (Nat.ceil ((C : ℝ) ^ p)) (s C)
      (Real.sqrt (polynomialNormalizedAPMoment p C + youngCapacityRegularizer C))
      (benchmarkHitCountWeights C) hpos (benchmarkHitCountWeights_nonneg C)
    have hscale : 0 ≤ (C : ℝ) ^ (p - 1 / p) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    dsimp [polynomialWeightedPrincipalMoment, polynomialWeightedRisk]
    constructor
    · have hh := mul_le_mul_of_nonneg_left h.1 hscale
      rw [mul_add] at hh
      convert hh using 1;
        simp only [← hAP]; ring
    · have hh := mul_le_mul_of_nonneg_left h.2 hscale
      rw [mul_add] at hh
      convert hh using 1;
        simp only [← hAP]; ring
  · exact hN

end
end NRRGProportionalCutoff
