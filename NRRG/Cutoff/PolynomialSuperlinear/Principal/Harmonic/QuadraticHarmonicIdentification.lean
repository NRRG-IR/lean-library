import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.UnconditionalHarmonicMoment

/-!
# Quadratic rank energy as a harmonic sum

The diagonal energy in the exact unconditional second moment is precisely
`harmonic K (2 * s)`. This removes the last auxiliary rank-energy notation.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Squaring a rank weight doubles its real exponent. -/
theorem rank_weight_sq_eq_double_exponent {K : ℕ} (r : Fin K) (s : ℝ) :
    (rank r ^ (-s)) ^ 2 = rank r ^ (-(2 * s)) := by
  have hr : 0 < rank r := by
    unfold rank
    positivity
  calc
    (rank r ^ (-s)) ^ 2 = rank r ^ (-s) * rank r ^ (-s) := by
      ring
    _ = rank r ^ ((-s) + (-s)) := by
      rw [Real.rpow_add hr]
    _ = rank r ^ (-(2 * s)) := by
      congr 1
      ring

/-- The diagonal quadratic energy is the harmonic sum at twice the exponent. -/
theorem principal_quadratic_energy_eq_harmonic (K : ℕ) (s : ℝ) :
    (∑ r : Fin K, (rank r ^ (-s)) ^ 2) = harmonic K (2 * s) := by
  unfold harmonic
  apply Finset.sum_congr rfl
  intro r _
  exact rank_weight_sq_eq_double_exponent r s

/-- Exact unconditional benchmark principal moment expressed using only
harmonic sums, with no separate quadratic rank energy. -/
theorem benchmarkNRRGSecondMoment_harmonic_closed (C K : ℕ) (s : ℝ)
    (hK : 2 ≤ K) (hCK : C ≤ K) :
    benchmarkNRRGSecondMoment C K s =
      (((C : ℝ) / (2 * (K : ℝ)) -
          ((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          harmonic K (2 * s) +
        (((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K s) ^ 2) /
        (harmonic C s) ^ 2 := by
  rw [benchmarkNRRGSecondMoment_harmonic C K s hK hCK,
      principal_quadratic_energy_eq_harmonic K s]

end
end NRRGProportionalCutoff
