import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.CanonicalMomentIdentification

/-!
# Transfer to the original finiteMSE objective

The canonical benchmark squared-error risk is definitionally the original
finiteMSE, with no asymptotic or feasibility assumptions. Consequently,
convergence of the normalized benchmark NRRG second moment transfers directly
to the normalized original finiteMSE at polynomial cutoffs.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The canonical benchmark risk and the original finiteMSE are identical. -/
theorem benchmarkNRRGRisk_eq_finiteMSE (C K : ℕ) (s : ℝ) :
    benchmarkNRRGRisk C K s = finiteMSE C K s := by
  rfl

/-- The polynomially normalized benchmark risk is the original normalized MSE. -/
theorem polynomialBenchmarkNRRGRisk_eq_finiteMSE
    (p : ℝ) (s : ℕ → ℝ) (C : ℕ) :
    polynomialBenchmarkNRRGRisk p s C =
      (C : ℝ) ^ (p - 1 / p) *
        finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) := by
  rw [polynomialBenchmarkNRRGRisk, benchmarkNRRGRisk_eq_finiteMSE]

/-- The principal NRRG second-moment limit determines the limit of the
original polynomial-cutoff finiteMSE. -/
theorem polynomial_finiteMSE_tendsto_of_principal
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (L : ℝ)
    (hN : Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
      Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
        finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C))
      Filter.atTop (nhds L) := by
  have hR := polynomial_benchmark_risk_tendsto_of_principal p hp s L hN
  have hfun : polynomialBenchmarkNRRGRisk p s =
      (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
        finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) := by
    funext C
    exact polynomialBenchmarkNRRGRisk_eq_finiteMSE p s C
  rw [← hfun]
  exact hR

end
end NRRGProportionalCutoff
