import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.CoefficientPurePower
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.QuadraticHarmonicIdentification

/-!
# Harmonic quadratic energy bound

For every finite cutoff and every real exponent, the diagonal harmonic
energy is bounded by the square of the full harmonic mass. This inequality
is independent of the polynomial cutoff and requires no sign condition on s.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Every nonnegative rank weight is bounded by the total harmonic mass. -/
theorem principal_rank_weight_le_harmonic {K : ℕ} (r : Fin K) (s : ℝ) :
    rank r ^ (-s) ≤ harmonic K s := by
  unfold harmonic
  exact Finset.single_le_sum
    (s := Finset.univ)
    (f := fun i : Fin K => rank i ^ (-s))
    (by
      intro i hi
      exact Real.rpow_nonneg (by unfold rank; positivity) _)
    (Finset.mem_univ r)

/-- The diagonal quadratic rank energy never exceeds the square of the
    full harmonic sum, for arbitrary real exponents. -/
theorem principal_harmonic_double_le_square (K : ℕ) (s : ℝ) :
    harmonic K (2 * s) ≤ (harmonic K s) ^ 2 := by
  rw [← principal_quadratic_energy_eq_harmonic]
  have hterm : ∀ r : Fin K,
      (rank r ^ (-s)) ^ 2 ≤
        rank r ^ (-s) * harmonic K s := by
    intro r
    have hw : 0 ≤ rank r ^ (-s) :=
      Real.rpow_nonneg (by unfold rank; positivity) _
    have hle := principal_rank_weight_le_harmonic r s
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hle)]
  calc
    (∑ r : Fin K, (rank r ^ (-s)) ^ 2) ≤
        ∑ r : Fin K, rank r ^ (-s) * harmonic K s := by
      apply Finset.sum_le_sum
      intro r hr
      exact hterm r
    _ = (harmonic K s) ^ 2 := by
      rw [← Finset.sum_mul]
      unfold harmonic
      ring

end
end NRRGProportionalCutoff
