import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.CoefficientPositivity

/-!
# Positivity and lower bounds for the polynomial principal moment

The diagonal and off-diagonal pieces of the exact polynomial-cutoff moment
are individually nonnegative.  In particular, the total moment dominates
the diagonal contribution, which itself dominates an explicit harmonic term.
These estimates hold for arbitrary (including cutoff-dependent) real exponents.
-/

namespace NRRGProportionalCutoff

noncomputable section

private def cutoff (p : ℝ) (C : ℕ) : ℕ := Nat.ceil ((C : ℝ) ^ p)

/-- Every finite reciprocal-rank harmonic sum is nonnegative. -/
theorem principal_harmonic_nonneg (K : ℕ) (s : ℝ) :
    0 ≤ harmonic K s := by
  unfold harmonic
  apply Finset.sum_nonneg
  intro r hr
  exact Real.rpow_nonneg (by unfold rank; positivity) _

/-- The off-diagonal contribution is nonnegative, with no restriction on s. -/
theorem polynomialPrincipalOffDiagonal_nonneg
    (p : ℝ) (s : ℕ → ℝ) (C : ℕ) (hC : 4 ≤ C)
    (hp : 1 < p) :
    0 ≤ polynomialPrincipalOffDiagonal p s C := by
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ cutoff p C := by
    unfold cutoff
    omega
  have hb := principal_offDiagonal_coefficient_nonneg C (cutoff p C) hK
  unfold polynomialPrincipalOffDiagonal
  change 0 ≤ (C : ℝ) ^ (p - 1 / p) *
    ((((C : ℝ) * ((C : ℝ) - 1)) /
      (3 * (cutoff p C : ℝ) * ((cutoff p C : ℝ) - 1))) *
      harmonic (cutoff p C) (s C) ^ 2) / harmonic C (s C) ^ 2
  have hpow : 0 ≤ (C : ℝ) ^ (p - 1 / p) :=
    Real.rpow_nonneg (by positivity) _
  exact div_nonneg (mul_nonneg hpow (mul_nonneg hb (sq_nonneg _))) (sq_nonneg _)

/-- The diagonal contribution is nonnegative for every exponent sequence. -/
theorem polynomialPrincipalDiagonal_nonneg
    (p : ℝ) (s : ℕ → ℝ) (C : ℕ) (hC : 4 ≤ C)
    (hp : 1 < p) :
    0 ≤ polynomialPrincipalDiagonal p s C := by
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  have hK : 2 ≤ cutoff p C := by
    unfold cutoff
    omega
  have ha := principal_diagonal_coefficient_lower_bound C (cutoff p C) hK hCK
  have hden : 0 ≤ (C : ℝ) / (6 * (cutoff p C : ℝ)) := by positivity
  have hcoef : 0 ≤ (C : ℝ) / (2 * (cutoff p C : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (cutoff p C : ℝ) * ((cutoff p C : ℝ) - 1)) := le_trans hden ha
  have hh := principal_harmonic_nonneg (cutoff p C) (2 * s C)
  have hpow : 0 ≤ (C : ℝ) ^ (p - 1 / p) :=
    Real.rpow_nonneg (by positivity) _
  unfold polynomialPrincipalDiagonal
  change 0 ≤ (C : ℝ) ^ (p - 1 / p) *
    (((C : ℝ) / (2 * (cutoff p C : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (cutoff p C : ℝ) * ((cutoff p C : ℝ) - 1))) *
      harmonic (cutoff p C) (2 * s C)) / harmonic C (s C) ^ 2
  exact div_nonneg (mul_nonneg hpow (mul_nonneg hcoef hh)) (sq_nonneg _)

/-- The principal moment dominates each of its nonnegative components. -/
theorem polynomialPrincipal_components_le_moment
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (C : ℕ) (hC : 4 ≤ C) :
    polynomialPrincipalDiagonal p s C ≤
        polynomialBenchmarkNRRGSecondMoment p s C ∧
      polynomialPrincipalOffDiagonal p s C ≤
        polynomialBenchmarkNRRGSecondMoment p s C := by
  rw [polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal p hp s C hC]
  constructor
  · exact le_add_of_nonneg_right (polynomialPrincipalOffDiagonal_nonneg p s C hC hp)
  · exact le_add_of_nonneg_left (polynomialPrincipalDiagonal_nonneg p s C hC hp)

/-- The normalized principal moment is eventually nonnegative. -/
theorem polynomialBenchmarkNRRGSecondMoment_eventually_nonneg
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      0 ≤ polynomialBenchmarkNRRGSecondMoment p s C := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  rw [polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal p hp s C hC]
  exact add_nonneg (polynomialPrincipalDiagonal_nonneg p s C hC hp)
    (polynomialPrincipalOffDiagonal_nonneg p s C hC hp)

end
end NRRGProportionalCutoff
