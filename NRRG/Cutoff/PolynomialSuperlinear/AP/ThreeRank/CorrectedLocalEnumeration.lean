import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.LocalOrientationTransfer

/-!
# Corrected six-interaction local enumeration

For three one-based ranks x < y < z the three active off-diagonal
pairs are (y,x), (z,x), (z,y). Their six ordered cross-products
have coefficients 2/z² + 4/(yz), not 2/z² + 6/(yz).
The earlier expression is a valid (looser) envelope, not an identity
for the six interactions. This module defines the exact six-term
algebraic mass independently of the previous envelope definitions.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Reciprocal weight of an active pair with first coordinate r. -/
def apThreeRankActiveWeight (C : ℕ) (r : ℝ) : ℝ :=
  1 / ((C : ℝ) * r)

/-- The exact sum of the six ordered cross-interactions of the three
    active off-diagonal pairs, grouped by their shared coordinate. -/
def apThreeRankSixCrossMass (C : ℕ) (y z : ℝ) : ℝ :=
  let u := apThreeRankActiveWeight C y
  let v := apThreeRankActiveWeight C z
  (u * v + v * u) + (v * v + v * v) + (u * v + v * u)

/-- Exact corrected six-interaction identity. -/
theorem apThreeRankSixCrossMass_eq (C : ℕ) (y z : ℝ) :
    apThreeRankSixCrossMass C y z =
      2 * (apThreeRankActiveWeight C z)^2 +
      4 * (apThreeRankActiveWeight C y) *
        (apThreeRankActiveWeight C z) := by
  unfold apThreeRankSixCrossMass
  ring

/-- The old local off-diagonal expression is a nonnegative envelope
    for the exact six-interaction expression. -/
theorem apThreeRankSixCrossMass_le_previous_envelope
    (C : ℕ) (y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
    apThreeRankSixCrossMass C y z ≤
      apThreeRankLocalOffDiagonal C 0 y z := by
  rw [apThreeRankSixCrossMass_eq]
  unfold apThreeRankActiveWeight apThreeRankLocalOffDiagonal
  have hprod : 0 ≤ (1 / ((C : ℝ) * y)) *
      (1 / ((C : ℝ) * z)) := by positivity
  nlinarith

/-- Improved sharp local bound, with coefficient six rather than eight. -/
theorem apThreeRankSixCrossMass_le_six
    (C : ℕ) (y z : ℝ)
    (hC : 0 < C) (hy : 0 < y) (hyz : y ≤ z) :
    apThreeRankSixCrossMass C y z ≤
      6 * (apThreeRankActiveWeight C y) *
        (apThreeRankActiveWeight C z) := by
  rw [apThreeRankSixCrossMass_eq]
  have hc : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hrec : apThreeRankActiveWeight C z ≤
      apThreeRankActiveWeight C y := by
    unfold apThreeRankActiveWeight
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_left hyz (le_of_lt hc)
  have hnonneg : 0 ≤ apThreeRankActiveWeight C z := by
    unfold apThreeRankActiveWeight
    positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hrec) hnonneg]

end
end NRRGProportionalCutoff
