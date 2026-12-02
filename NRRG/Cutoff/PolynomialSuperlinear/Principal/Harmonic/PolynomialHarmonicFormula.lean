import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.QuadraticHarmonicIdentification
import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.CanonicalMomentIdentification

/-!
# Exact harmonic representation at polynomial cutoffs

For p > 1 and all sufficiently large C, the normalized principal benchmark
second moment equals its explicit diagonal/off-diagonal harmonic expression.
No asymptotic estimates are used in this identity.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- At every polynomial cutoff with C ≥ 4, the exact finite harmonic
identity applies. -/
theorem polynomialBenchmarkNRRGSecondMoment_harmonic_of_ge_four
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (C : ℕ)
    (hC : 4 ≤ C) :
    polynomialBenchmarkNRRGSecondMoment p s C =
      (C : ℝ) ^ (p - 1 / p) *
        (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ)) -
            ((C : ℝ) * ((C : ℝ) - 1)) /
              (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
                ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) *
            harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s C) +
          (((C : ℝ) * ((C : ℝ) - 1)) /
              (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
                ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) *
            (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2) /
          (harmonic C (s C)) ^ 2 := by
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ Nat.ceil ((C : ℝ) ^ p) := by omega
  unfold polynomialBenchmarkNRRGSecondMoment
  rw [benchmarkNRRGSecondMoment_harmonic_closed C _ (s C) hK hCK]
  ring

/-- The same exact representation holds eventually along the natural-number
cutoff parameter. -/
theorem polynomialBenchmarkNRRGSecondMoment_harmonic_eventually
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      polynomialBenchmarkNRRGSecondMoment p s C =
        (C : ℝ) ^ (p - 1 / p) *
          (((C : ℝ) / (2 * (Nat.ceil ((C : ℝ) ^ p) : ℝ)) -
              ((C : ℝ) * ((C : ℝ) - 1)) /
                (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
                  ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) *
              harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s C) +
            (((C : ℝ) * ((C : ℝ) - 1)) /
                (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
                  ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))) *
              (harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C)) ^ 2) /
            (harmonic C (s C)) ^ 2 := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  exact polynomialBenchmarkNRRGSecondMoment_harmonic_of_ge_four p hp s C hC

end
end NRRGProportionalCutoff
