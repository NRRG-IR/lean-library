import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.MomentUpperBound

/-!
# Complementary lower bounds for the principal second moment

The exact harmonic representation and coefficient positivity yield two
simultaneous finite-cutoff lower bounds. No asymptotic hypothesis on the
reciprocal-rank exponent is needed.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The principal second moment dominates the diagonal harmonic energy,
with the uniform coefficient `C/(6*K)`. -/
theorem benchmarkNRRGSecondMoment_diagonal_lower_bound
    (C K : ℕ) (s : ℝ) (hK : 2 ≤ K) (hCK : C ≤ K) :
    ((C : ℝ) / (6 * (K : ℝ))) * harmonic K (2 * s) /
        (harmonic C s) ^ 2 ≤ benchmarkNRRGSecondMoment C K s := by
  rw [benchmarkNRRGSecondMoment_harmonic_closed C K s hK hCK]
  have ha := principal_diagonal_coefficient_lower_bound C K hK hCK
  have hb := principal_offDiagonal_coefficient_nonneg C K hK
  have hd : 0 ≤ harmonic K (2 * s) := by
    unfold harmonic
    exact Finset.sum_nonneg (by
      intro r hr
      exact Real.rpow_nonneg (by unfold rank; positivity) _)
  have hs : 0 ≤ (harmonic K s) ^ 2 := sq_nonneg _
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hd,
    mul_nonneg hb hs]

/-- The same moment dominates its off-diagonal harmonic contribution. -/
theorem benchmarkNRRGSecondMoment_offDiagonal_lower_bound
    (C K : ℕ) (s : ℝ) (hK : 2 ≤ K) (hCK : C ≤ K) :
    (((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        (harmonic K s) ^ 2 / (harmonic C s) ^ 2 ≤
      benchmarkNRRGSecondMoment C K s := by
  rw [benchmarkNRRGSecondMoment_harmonic_closed C K s hK hCK]
  have ha := principal_diagonal_coefficient_lower_bound C K hK hCK
  have hbase : 0 ≤ (C : ℝ) / (6 * (K : ℝ)) := by positivity
  have hcoef : 0 ≤ (C : ℝ) / (2 * (K : ℝ)) -
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1)) := le_trans hbase ha
  have hd : 0 ≤ harmonic K (2 * s) := by
    unfold harmonic
    exact Finset.sum_nonneg (by
      intro r hr
      exact Real.rpow_nonneg (by unfold rank; positivity) _)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg hcoef hd]

end
end NRRGProportionalCutoff
