import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.Deficit
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.PolynomialHarmonicFormula

/-!
# Exact harmonic deficit at superlinear polynomial cutoffs

The finite-cutoff harmonic-deficit identity transfers to the polynomial
benchmark normalization, including when the exponent varies with C.
No harmonic asymptotic estimates are assumed.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Exact normalized harmonic-deficit identity for every C ≥ 4. -/
theorem polynomialBenchmarkNRRGSecondMoment_exact_harmonic_deficit_of_ge_four
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (C : ℕ) (hC : 4 ≤ C) :
    (C : ℝ) ^ (p - 1 / p) *
        (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ))) *
          (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2 /
          (harmonic C (s C)) ^ 2) -
      polynomialBenchmarkNRRGSecondMoment p s C =
      (C : ℝ) ^ (p - 1 / p) *
        ((((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ))) -
            ((C : ℝ) * ((C : ℝ) - 1)) /
              (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
                ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) *
          ((harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2 -
            harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s C)) /
          (harmonic C (s C)) ^ 2) := by
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
  have hdef := benchmarkNRRGSecondMoment_exact_harmonic_deficit
    C (Nat.ceil ((C : ℝ) ^ p)) (s C) hK hCK
  unfold polynomialBenchmarkNRRGSecondMoment
  calc
    (C : ℝ) ^ (p - 1 / p) *
        (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ))) *
          (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2 /
          (harmonic C (s C)) ^ 2) -
      (C : ℝ) ^ (p - 1 / p) *
        benchmarkNRRGSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) (s C) =
      (C : ℝ) ^ (p - 1 / p) *
        ((((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ))) *
          (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2 /
          (harmonic C (s C)) ^ 2) -
          benchmarkNRRGSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) (s C)) := by ring
    _ = _ := by rw [hdef]

/-- The exact deficit is nonnegative at every sufficiently large cutoff. -/
theorem polynomialBenchmarkNRRGSecondMoment_exact_deficit_nonneg
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      0 ≤ (C : ℝ) ^ (p - 1 / p) *
          (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ))) *
            (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2 /
            (harmonic C (s C)) ^ 2) -
        polynomialBenchmarkNRRGSecondMoment p s C := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
  have hdef := benchmarkNRRGSecondMoment_exact_deficit_nonneg
    C (Nat.ceil ((C : ℝ) ^ p)) (s C) hK hCK
  unfold polynomialBenchmarkNRRGSecondMoment
  have hscale : 0 ≤ (C : ℝ) ^ (p - 1 / p) :=
    Real.rpow_nonneg (by positivity) _
  have hmul : 0 ≤ (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ))) *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2 /
        (harmonic C (s C)) ^ 2 -
        benchmarkNRRGSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) (s C)) :=
    mul_nonneg hscale hdef
  convert hmul using 1; ring

end
end NRRGProportionalCutoff
