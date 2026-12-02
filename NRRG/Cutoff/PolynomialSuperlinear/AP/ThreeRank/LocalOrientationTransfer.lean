import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.LocalAlgebra

/-!
# Local three-rank orientation transfer

The three active off-diagonal pairs for one-based ranks x < y < z
are (y,x), (z,x), (z,y). The six cross-interactions give one
(11) contribution, two mixed contributions, and one (22) contribution.
This module makes the corresponding real-algebraic identity explicit,
without yet claiming a reindexing theorem for the global Finset mass.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Local mass in the (11) orientation, including both pair orders. -/
def apThreeRankLocal11 (C : ℕ) (z : ℝ) : ℝ :=
  2 * (1 / ((C : ℝ) * z)) ^ 2

/-- Local mass in each of the two mixed orientations. -/
def apThreeRankLocal12 (C : ℕ) (y z : ℝ) : ℝ :=
  2 * (1 / ((C : ℝ) * y)) * (1 / ((C : ℝ) * z))

/-- Local mass in the (22) orientation, including both pair orders. -/
def apThreeRankLocal22 (C : ℕ) (y z : ℝ) : ℝ :=
  2 * (1 / ((C : ℝ) * y)) * (1 / ((C : ℝ) * z))

/-- The local off-diagonal expression is exactly the sum of the
    four orientation contributions, using mixed-orientation symmetry. -/
theorem apThreeRankLocal_orientation_identity (C : ℕ) (x y z : ℝ) :
    apThreeRankLocalOffDiagonal C x y z =
      apThreeRankLocal11 C z +
      2 * apThreeRankLocal12 C y z +
      apThreeRankLocal22 C y z := by
  unfold apThreeRankLocalOffDiagonal apThreeRankLocal11
    apThreeRankLocal12 apThreeRankLocal22
  ring

/-- The exact local orientation decomposition inherits the sharp
    reciprocal-product bound whenever 0 < y ≤ z and C > 0. -/
theorem apThreeRankLocal_orientation_bound (C : ℕ) (y z : ℝ)
    (hC : 0 < C) (hy : 0 < y) (hyz : y ≤ z) :
    apThreeRankLocal11 C z +
      2 * apThreeRankLocal12 C y z +
      apThreeRankLocal22 C y z ≤
      8 * (1 / ((C : ℝ) * y)) * (1 / ((C : ℝ) * z)) := by
  rw [← apThreeRankLocal_orientation_identity C 0 y z]
  exact apThreeRankLocalOffDiagonal_le_six C y z hC hy hyz

/-- The (11) orientation is dominated by the (22) orientation
    when the ranks are ordered. -/
theorem apThreeRankLocal11_le_22 (C : ℕ) (y z : ℝ)
    (hC : 0 < C) (hy : 0 < y) (hyz : y ≤ z) :
    apThreeRankLocal11 C z ≤ apThreeRankLocal22 C y z := by
  unfold apThreeRankLocal11 apThreeRankLocal22
  have hc : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hrec : 1 / ((C : ℝ) * z) ≤ 1 / ((C : ℝ) * y) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact mul_le_mul_of_nonneg_left hyz (le_of_lt hc)
  have hnonneg : 0 ≤ 1 / ((C : ℝ) * z) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hrec) hnonneg]

end
end NRRGProportionalCutoff
