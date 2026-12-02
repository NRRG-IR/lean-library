import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.EnergyBound
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.CoefficientPositivity

/-!
# A uniform harmonic upper bound for the principal second moment

The exact diagonal/off-diagonal representation and the harmonic-energy
inequality imply a finite-cutoff upper bound, valid for every real exponent.
This does not presume any harmonic asymptotics.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- At feasible finite cutoffs, the second moment is bounded by the
    squared ratio of full harmonic mass to head harmonic mass, multiplied
    by the total coefficient `C/(2*K)`. -/
theorem benchmarkNRRGSecondMoment_harmonic_upper_bound
    (C K : ℕ) (s : ℝ) (hK : 2 ≤ K) (hCK : C ≤ K) :
    benchmarkNRRGSecondMoment C K s ≤
      ((C : ℝ) / (2 * (K : ℝ))) *
        (harmonic K s) ^ 2 / (harmonic C s) ^ 2 := by
  rw [benchmarkNRRGSecondMoment_harmonic_closed C K s hK hCK]
  have ha := principal_diagonal_coefficient_lower_bound C K hK hCK
  have hcoef : 0 ≤ (C : ℝ) / (2 * (K : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1)) := by
    have hbase : 0 ≤ (C : ℝ) / (6 * (K : ℝ)) := by positivity
    exact le_trans hbase ha
  have hh := principal_harmonic_double_le_square K s
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hh hcoef
  nlinarith

/-- The same bound holds at all sufficiently large polynomial cutoffs,
    even when the reciprocal-rank exponent varies with `C`. -/
theorem polynomialBenchmarkNRRGSecondMoment_harmonic_upper_bound
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤
        (C : ℝ) ^ (p - 1 / p) *
          (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ))) *
            (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2 /
            (harmonic C (s C)) ^ 2) := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
  unfold polynomialBenchmarkNRRGSecondMoment
  have h := benchmarkNRRGSecondMoment_harmonic_upper_bound C
    (Nat.ceil ((C : ℝ) ^ p)) (s C) hK hCK
  exact mul_le_mul_of_nonneg_left h
    (Real.rpow_nonneg (by positivity) _)

end
end NRRGProportionalCutoff
