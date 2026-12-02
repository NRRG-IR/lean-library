import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.CanonicalWeightedTransfer

/-!
# Canonical second-moment identification

Identify the weighted NRRG principal moment and squared-error risk with
unconditional benchmark averages over the canonical hit-count law.
The identities hold whenever C ≤ K; their polynomial versions hold eventually.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Unconditional NRRG second moment under the benchmark hit-count law. -/
def benchmarkNRRGSecondMoment (C K : ℕ) (s : ℝ) : ℝ :=
  (∑ m : Fin (C + 1),
    maskMean K m.val (fun R => (nrrg C s R) ^ 2)) / ((C : ℝ) + 1)

/-- Unconditional squared-error risk under the same sampling law. -/
def benchmarkNRRGRisk (C K : ℕ) (s : ℝ) : ℝ :=
  (∑ m : Fin (C + 1),
    maskMean K m.val (fun R => (nrrg C s R - ap C R) ^ 2)) /
      ((C : ℝ) + 1)

theorem benchmarkNRRGSecondMoment_weighted (C K : ℕ) (s : ℝ)
    (hCK : C ≤ K) :
    hitCountMixture C K s (benchmarkHitCountWeights C)
      (fun m => maskMean K m (fun R => (nrrg C s R) ^ 2)) =
    benchmarkNRRGSecondMoment C K s := by
  unfold hitCountMixture benchmarkNRRGSecondMoment
  exact benchmarkHitCountWeights_sum C K hCK _

theorem benchmarkNRRGRisk_weighted (C K : ℕ) (s : ℝ)
    (hCK : C ≤ K) :
    hitCountMixture C K s (benchmarkHitCountWeights C)
      (fun m => maskMean K m
        (fun R => (nrrg C s R - ap C R) ^ 2)) =
    benchmarkNRRGRisk C K s := by
  unfold hitCountMixture benchmarkNRRGRisk
  exact benchmarkHitCountWeights_sum C K hCK _

/-- Normalized unconditional NRRG second moment at the polynomial cutoff. -/
def polynomialBenchmarkNRRGSecondMoment (p : ℝ) (s : ℕ → ℝ)
    (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    benchmarkNRRGSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) (s C)

/-- Normalized unconditional squared-error risk at the polynomial cutoff. -/
def polynomialBenchmarkNRRGRisk (p : ℝ) (s : ℕ → ℝ)
    (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    benchmarkNRRGRisk C (Nat.ceil ((C : ℝ) ^ p)) (s C)

theorem polynomial_weighted_principal_eq_benchmark_eventually
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      polynomialWeightedPrincipalMoment p s benchmarkHitCountWeights C =
        polynomialBenchmarkNRRGSecondMoment p s C := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  unfold polynomialWeightedPrincipalMoment polynomialBenchmarkNRRGSecondMoment
  rw [benchmarkNRRGSecondMoment_weighted C _ (s C) hCK]

theorem polynomial_weighted_risk_eq_benchmark_eventually
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      polynomialWeightedRisk p s benchmarkHitCountWeights C =
        polynomialBenchmarkNRRGRisk p s C := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  unfold polynomialWeightedRisk polynomialBenchmarkNRRGRisk
  rw [benchmarkNRRGRisk_weighted C _ (s C) hCK]

/-- Transfer directly between unconditional benchmark moments. -/
theorem polynomial_benchmark_risk_tendsto_of_principal
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (L : ℝ)
    (hN : Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (polynomialBenchmarkNRRGRisk p s)
      Filter.atTop (nhds L) := by
  have hN' : Filter.Tendsto
      (polynomialWeightedPrincipalMoment p s benchmarkHitCountWeights)
      Filter.atTop (nhds L) :=
    (Filter.tendsto_congr'
      (polynomial_weighted_principal_eq_benchmark_eventually p hp s)).2 hN
  have hR' := polynomial_canonical_weighted_risk_tendsto_of_principal
    p hp s L hN'
  exact (Filter.tendsto_congr'
    (polynomial_weighted_risk_eq_benchmark_eventually p hp s)).1 hR'

end
end NRRGProportionalCutoff
