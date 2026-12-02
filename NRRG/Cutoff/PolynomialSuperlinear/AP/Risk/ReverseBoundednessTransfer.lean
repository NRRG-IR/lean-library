import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.LogarithmicProfileTransfer

/-! Reverse boundedness transfer using the canonical weighted Young sandwich.
The fixed parameter 1/2 gives N ≤ 2 R + 2 A eventually. -/
namespace NRRGProportionalCutoff
open Filter Topology
noncomputable section

/-- The canonical normalized Young sandwich for any fixed positive parameter. -/
theorem polynomial_benchmark_fixed_young_sandwich
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (e : ℝ) (he : 0 < e) :
    ∀ᶠ C : ℕ in atTop,
      (1 - e) * polynomialBenchmarkNRRGSecondMoment p s C +
        (1 - 1 / e) * polynomialNormalizedAPMoment p C ≤
        polynomialBenchmarkNRRGRisk p s C ∧
      polynomialBenchmarkNRRGRisk p s C ≤
        (1 + e) * polynomialBenchmarkNRRGSecondMoment p s C +
          (1 + 1 / e) * polynomialNormalizedAPMoment p C := by
  filter_upwards [polynomial_benchmarkHitCountWeights_AP_identification p hp s,
    polynomial_weighted_principal_eq_benchmark_eventually p hp s,
    polynomial_weighted_risk_eq_benchmark_eventually p hp s] with C hA hN hR
  rw [← hN, ← hR]
  have h := weighted_young_sandwich C (Nat.ceil ((C : ℝ) ^ p)) (s C)
    e (benchmarkHitCountWeights C) he (benchmarkHitCountWeights_nonneg C)
  have hscale : 0 ≤ (C : ℝ) ^ (p - 1 / p) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  dsimp [polynomialWeightedPrincipalMoment, polynomialWeightedRisk]
  constructor
  · have hh := mul_le_mul_of_nonneg_left h.1 hscale
    rw [mul_add] at hh
    convert hh using 1; rw [← hA]
    ring
  · have hh := mul_le_mul_of_nonneg_left h.2 hscale
    rw [mul_add] at hh
    convert hh using 1; rw [← hA]
    ring

/-- Reverse comparison at the original normalized MSE. -/
theorem polynomial_principal_le_twice_finiteMSE_add_AP
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤
        2 * ((C : ℝ) ^ (p - 1 / p) *
          finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) +
        2 * polynomialNormalizedAPMoment p C := by
  filter_upwards [polynomial_benchmark_fixed_young_sandwich p hp s
    (1 / 2) (by norm_num)] with C h
  have hh := h.1
  norm_num at hh
  rw [polynomialBenchmarkNRRGRisk_eq_finiteMSE] at hh
  linarith

/-- An eventual MSE upper bound yields an eventual principal upper bound. -/
theorem polynomial_principal_bounded_of_finiteMSE_bounded
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M : ℝ)
    (hM : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) *
        finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) :
    ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ 2 * M + 2 := by
  have hA := (polynomialNormalizedAPMoment_tendsto_zero p hp).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hA, hM, polynomial_principal_le_twice_finiteMSE_add_AP p hp s]
    with C ha hm hn
  have ha' : polynomialNormalizedAPMoment p C < 1 := ha
  linarith

/-- Bounded normalized MSE forces canonical exponent convergence. -/
theorem polynomial_finiteMSE_bounded_tendsto_canonical
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M : ℝ)
    (hM : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) *
        finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) :
    Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)) := by
  exact principal_bounded_moment_tendsto_canonical p hp s (2 * M + 2)
    (polynomial_principal_bounded_of_finiteMSE_bounded p hp s M hM)

end
end NRRGProportionalCutoff
