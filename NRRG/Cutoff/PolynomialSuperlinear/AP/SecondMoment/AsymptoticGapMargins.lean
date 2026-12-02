import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.ExponentGapCertificate

/-!
# Explicit positive margins for superlinear AP second-moment decay

The singleton and higher-support terms have strictly positive power gaps
relative to the minimax scale. We choose a common positive margin, half
of the smaller gap, for subsequent log-power asymptotic estimates.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- A common strictly positive power margin for both contributions. -/
def apSecondMomentGapMargin (p : ℝ) : ℝ :=
  min (1 + 1 / p) ((p - 1) ^ 2 / p) / 2

theorem apSecondMomentGapMargin_pos (p : ℝ) (hp : 1 < p) :
    0 < apSecondMomentGapMargin p := by
  have hp0 : 0 < p := by linarith
  have hfirst : 0 < 1 + 1 / p := by
    have : 0 < 1 / p := one_div_pos.mpr hp0
    linarith
  have hsecond : 0 < (p - 1) ^ 2 / p := by
    apply div_pos
    · exact sq_pos_of_pos (by linarith)
    · exact hp0
  unfold apSecondMomentGapMargin
  exact half_pos (lt_min hfirst hsecond)

theorem apSecondMomentGapMargin_le_singleton (p : ℝ) (hp : 1 < p) :
    apSecondMomentGapMargin p ≤ (p + 1) - (p - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hfirst : 0 ≤ 1 + 1 / p := by
    have : 0 < 1 / p := one_div_pos.mpr hp0
    linarith
  have hmin : min (1 + 1 / p) ((p - 1) ^ 2 / p) ≤ 1 + 1 / p :=
    min_le_left _ _
  unfold apSecondMomentGapMargin
  linarith

theorem apSecondMomentGapMargin_le_fourRank (p : ℝ) (hp : 1 < p) :
    apSecondMomentGapMargin p ≤ (2 * p - 2) - (p - 1 / p) := by
  rw [apFourRank_exponent_gap_exact p hp]
  have hp0 : 0 < p := by linarith
  have hsecond : 0 ≤ (p - 1) ^ 2 / p :=
    div_nonneg (sq_nonneg _) (le_of_lt hp0)
  have hmin : min (1 + 1 / p) ((p - 1) ^ 2 / p) ≤ (p - 1) ^ 2 / p :=
    min_le_right _ _
  unfold apSecondMomentGapMargin
  linarith

end
end NRRGProportionalCutoff
