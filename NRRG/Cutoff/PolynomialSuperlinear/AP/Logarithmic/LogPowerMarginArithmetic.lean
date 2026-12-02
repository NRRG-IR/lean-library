import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.AsymptoticGapMargins

/-!
# Arithmetic allocation of a positive power margin

Reserve one quarter of the common margin for each logarithmic factor.
The remaining half is a strictly positive decay exponent.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Exponent assigned to each logarithmic factor. -/
def apLogFactorExponent (p : ℝ) : ℝ :=
  apSecondMomentGapMargin p / 4

/-- Exponent left over after absorbing two logarithmic factors. -/
def apLogRemainderExponent (p : ℝ) : ℝ :=
  apSecondMomentGapMargin p / 2

theorem apLogFactorExponent_pos (p : ℝ) (hp : 1 < p) :
    0 < apLogFactorExponent p := by
  unfold apLogFactorExponent
  have h := apSecondMomentGapMargin_pos p hp
  linarith

theorem apLogRemainderExponent_pos (p : ℝ) (hp : 1 < p) :
    0 < apLogRemainderExponent p := by
  unfold apLogRemainderExponent
  have h := apSecondMomentGapMargin_pos p hp
  linarith

theorem apLogPowerBudget (p : ℝ) :
    2 * apLogFactorExponent p + apLogRemainderExponent p =
      apSecondMomentGapMargin p := by
  unfold apLogFactorExponent apLogRemainderExponent
  ring

theorem apLogRemainder_le_singleton_gap (p : ℝ) (hp : 1 < p) :
    apLogRemainderExponent p ≤ (p + 1) - (p - 1 / p) := by
  have h := apSecondMomentGapMargin_le_singleton p hp
  have hpos := apSecondMomentGapMargin_pos p hp
  unfold apLogRemainderExponent
  linarith

theorem apLogRemainder_le_fourRank_gap (p : ℝ) (hp : 1 < p) :
    apLogRemainderExponent p ≤ (2 * p - 2) - (p - 1 / p) := by
  have h := apSecondMomentGapMargin_le_fourRank p hp
  have hpos := apSecondMomentGapMargin_pos p hp
  unfold apLogRemainderExponent
  linarith

end
end NRRGProportionalCutoff
