import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.MomentLowerBound

/-!
# Exact harmonic deficit identity for the principal second moment

The gap between the universal harmonic upper envelope and the actual
principal second moment is exactly the diagonal coefficient times the
nonnegative harmonic dispersion energy. This is a finite identity,
valid for every real reciprocal-rank exponent.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The harmonic dispersion energy is nonnegative for any real exponent. -/
theorem principal_harmonic_dispersion_nonneg (K : ℕ) (s : ℝ) :
    0 ≤ (harmonic K s) ^ 2 - harmonic K (2 * s) := by
  exact sub_nonneg.mpr (principal_harmonic_double_le_square K s)

/-- The difference between the harmonic upper envelope and the second
moment is exactly the diagonal coefficient times harmonic dispersion. -/
theorem benchmarkNRRGSecondMoment_exact_harmonic_deficit
    (C K : ℕ) (s : ℝ) (hK : 2 ≤ K) (hCK : C ≤ K) :
    ((C : ℝ) / (2 * (K : ℝ))) *
        (harmonic K s) ^ 2 / (harmonic C s) ^ 2 -
      benchmarkNRRGSecondMoment C K s =
      (((C : ℝ) / (2 * (K : ℝ))) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        ((harmonic K s) ^ 2 - harmonic K (2 * s)) /
          (harmonic C s) ^ 2 := by
  rw [benchmarkNRRGSecondMoment_harmonic_closed C K s hK hCK]
  ring

/-- The harmonic deficit is nonnegative, recovering the upper bound
from the exact decomposition rather than a termwise estimate. -/
theorem benchmarkNRRGSecondMoment_exact_deficit_nonneg
    (C K : ℕ) (s : ℝ) (hK : 2 ≤ K) (hCK : C ≤ K) :
    0 ≤ ((C : ℝ) / (2 * (K : ℝ))) *
        (harmonic K s) ^ 2 / (harmonic C s) ^ 2 -
      benchmarkNRRGSecondMoment C K s := by
  rw [benchmarkNRRGSecondMoment_exact_harmonic_deficit C K s hK hCK]
  have ha := principal_diagonal_coefficient_lower_bound C K hK hCK
  have hbase : 0 ≤ (C : ℝ) / (6 * (K : ℝ)) := by positivity
  have hcoef : 0 ≤ (C : ℝ) / (2 * (K : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1)) := le_trans hbase ha
  exact div_nonneg
    (mul_nonneg hcoef (principal_harmonic_dispersion_nonneg K s))
    (sq_nonneg _)

end
end NRRGProportionalCutoff
