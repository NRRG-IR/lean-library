import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.WeightedTransfer

/-!
# Identifying weighted AP moments with the benchmark AP moment

The benchmark decomposition is supplied as an explicit hypothesis until the
source definition of `benchmarkAPSecondMoment` is available. Once established,
this module derives the polynomial AP identity and risk transfer without an
independent `hAP` hypothesis.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The finite hit-count decomposition needed to identify the AP moment. -/
def BenchmarkAPWeightDecomposition (weights : ℕ → ℕ → ℝ) : Prop :=
  ∀ (C K : ℕ),
    hitCountMixture C K 0 (weights C)
      (fun m => maskMean K m (fun R => (ap C R) ^ 2)) =
      benchmarkAPSecondMoment C K

/-- The mixture does not actually depend on the dummy exponent parameter. -/
theorem hitCountMixture_exponent_irrelevant
    (C K : ℕ) (s : ℝ) (weights : ℕ → ℝ) (f : ℕ → ℝ) :
    hitCountMixture C K s weights f = hitCountMixture C K 0 weights f := by
  rfl

/-- A benchmark decomposition yields exactly the AP-moment identification
required by the weighted Young transfer theorem. -/
theorem polynomial_weighted_AP_moment_identification
    (p : ℝ) (s : ℕ → ℝ) (weights : ℕ → ℕ → ℝ)
    (hdecomp : BenchmarkAPWeightDecomposition weights) :
    ∀ (C : ℕ),
      (C : ℝ) ^ (p - 1 / p) *
        hitCountMixture C (Nat.ceil ((C : ℝ) ^ p)) (s C) (weights C)
          (fun m => maskMean (Nat.ceil ((C : ℝ) ^ p)) m
            (fun R => (ap C R) ^ 2)) =
        polynomialNormalizedAPMoment p C := by
  intro C
  unfold polynomialNormalizedAPMoment
  rw [hitCountMixture_exponent_irrelevant]
  rw [hdecomp C (Nat.ceil ((C : ℝ) ^ p))]

/-- Weighted risk transfer using the benchmark decomposition, without
an independent polynomial AP-identification assumption. -/
theorem polynomial_weighted_risk_tendsto_of_benchmark_decomposition
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (weights : ℕ → ℕ → ℝ) (L : ℝ)
    (hw : ∀ C m, 0 ≤ weights C m)
    (hdecomp : BenchmarkAPWeightDecomposition weights)
    (hN : Filter.Tendsto (polynomialWeightedPrincipalMoment p s weights)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (polynomialWeightedRisk p s weights)
      Filter.atTop (nhds L) := by
  apply polynomial_weighted_risk_tendsto_of_principal p hp s weights L hw
  · exact polynomial_weighted_AP_moment_identification p s weights hdecomp
  · exact hN

end
end NRRGProportionalCutoff
