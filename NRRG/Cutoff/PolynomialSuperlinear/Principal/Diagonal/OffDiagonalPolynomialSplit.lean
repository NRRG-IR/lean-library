import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.PolynomialHarmonicFormula

/-!
# Polynomial principal moment: exact diagonal/off-diagonal decomposition

The two terms are defined separately so subsequent asymptotic estimates can
be proved for each term and recombined by addition of limits.
-/

namespace NRRGProportionalCutoff

noncomputable section

private def cutoff (p : ℝ) (C : ℕ) : ℕ := Nat.ceil ((C : ℝ) ^ p)

/-- The diagonal contribution to the scaled second moment. -/
def polynomialPrincipalDiagonal (p : ℝ) (s : ℕ → ℝ) (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    (((C : ℝ) / (2 * (cutoff p C : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (cutoff p C : ℝ) * ((cutoff p C : ℝ) - 1))) *
      harmonic (cutoff p C) (2 * s C)) /
    (harmonic C (s C)) ^ 2

/-- The off-diagonal contribution to the scaled second moment. -/
def polynomialPrincipalOffDiagonal (p : ℝ) (s : ℕ → ℝ) (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) *
    ((((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (cutoff p C : ℝ) * ((cutoff p C : ℝ) - 1))) *
      (harmonic (cutoff p C) (s C)) ^ 2) /
    (harmonic C (s C)) ^ 2

/-- Exact separation of the polynomial benchmark moment into its diagonal
and off-diagonal contributions, valid at every cutoff C ≥ 4. -/
theorem polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (C : ℕ) (hC : 4 ≤ C) :
    polynomialBenchmarkNRRGSecondMoment p s C =
      polynomialPrincipalDiagonal p s C +
        polynomialPrincipalOffDiagonal p s C := by
  rw [polynomialBenchmarkNRRGSecondMoment_harmonic_of_ge_four p hp s C hC]
  unfold polynomialPrincipalDiagonal polynomialPrincipalOffDiagonal cutoff
  ring

/-- The exact decomposition holds eventually along the cutoff sequence. -/
theorem polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal_eventually
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      polynomialBenchmarkNRRGSecondMoment p s C =
        polynomialPrincipalDiagonal p s C +
          polynomialPrincipalOffDiagonal p s C := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  exact polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal p hp s C hC

end
end NRRGProportionalCutoff
