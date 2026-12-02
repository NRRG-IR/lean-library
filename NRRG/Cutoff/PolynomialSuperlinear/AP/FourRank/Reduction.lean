import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.LogCutoffUnconditional
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.EnvelopePositivity

/-!
# Four-support cutoff reduction

This module isolates the four-support coefficient and proves that the
four-support envelope vanishes whenever the capacity is below four.
It also transfers any proved coefficient bound to the complete four-support
envelope. The coefficient bound itself remains a separate arithmetic task.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The four-support sampling coefficient. -/
def apFourRankSamplingCoefficient (C K : ℕ) : ℝ :=
  ((C + 1).choose 5 : ℝ) /
    (((C : ℝ) + 1) * (K.choose 4 : ℝ))

/-- The coefficient vanishes if fewer than four relevant items are available. -/
theorem apFourRankSamplingCoefficient_eq_zero_of_lt (C K : ℕ)
    (hC : C < 4) :
    apFourRankSamplingCoefficient C K = 0 := by
  unfold apFourRankSamplingCoefficient
  have h : C + 1 < 5 := by omega
  rw [Nat.choose_eq_zero_of_lt h]
  simp

/-- The entire four-support envelope vanishes below capacity four. -/
theorem apSecondMomentEnvelopeFour_eq_zero_of_lt (C K : ℕ)
    (hC : C < 4) :
    apSecondMomentEnvelopeFour C K = 0 := by
  unfold apSecondMomentEnvelopeFour
  have h : C + 1 < 5 := by omega
  rw [Nat.choose_eq_zero_of_lt h]
  simp

/-- The four-support envelope is exactly its coefficient times the
previously established unrestricted-weight quadratic envelope. -/
theorem apSecondMomentEnvelopeFour_eq_coefficient (C K : ℕ) :
    apSecondMomentEnvelopeFour C K =
      apFourRankSamplingCoefficient C K * ((K : ℝ) / (C : ℝ)) ^ 2 := by
  rfl

/-- A coefficient bound transfers to the four-support moment envelope. -/
theorem apSecondMomentEnvelopeFour_le_of_coefficient_bound
    (C K : ℕ) (B : ℝ)
    (hcoef : apFourRankSamplingCoefficient C K ≤ B) :
    apSecondMomentEnvelopeFour C K ≤ B * ((K : ℝ) / (C : ℝ)) ^ 2 := by
  rw [apSecondMomentEnvelopeFour_eq_coefficient]
  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

end
end NRRGProportionalCutoff
