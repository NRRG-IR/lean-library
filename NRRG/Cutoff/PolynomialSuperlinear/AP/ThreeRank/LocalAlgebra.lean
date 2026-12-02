import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.OrientationEnvelope

/-!
# Three-rank local algebra

For positive one-based ranks x < y < z, the nonzero off-diagonal
ordered pairs are (y,x), (z,x), and (z,y). Their six ordered
cross-interactions split into three orientation classes.

The identities here isolate the algebraic part of the local enumeration;
the global reindexing of the original Finset sums is a separate task.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The local off-diagonal mass, expressed using the three active weights. -/
def apThreeRankLocalOffDiagonal (C : ℕ) (_x y z : ℝ) : ℝ :=
  2 * ((1 / ((C : ℝ) * z)) ^ 2) +
  6 * ((1 / ((C : ℝ) * y)) * (1 / ((C : ℝ) * z)))

/-- Exact local orientation formula, with no asymptotic approximation. -/
theorem apThreeRankLocalOffDiagonal_eq (C : ℕ) (x y z : ℝ)
    (hC : 0 < C) (hy : y ≠ 0) (hz : z ≠ 0) :
    apThreeRankLocalOffDiagonal C x y z =
      (2 / (C : ℝ)^2) * (1 / z^2 + 3 / (y*z)) := by
  unfold apThreeRankLocalOffDiagonal
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  field_simp
  ring

/-- For 1 ≤ y < z, each of the three local off-diagonal
    orientation masses is bounded by 2/(C² y z), except that
    the (11) orientation has the still smaller denominator z². -/
theorem apThreeRankLocalOffDiagonal_le_six (C : ℕ) (y z : ℝ)
    (hC : 0 < C) (hy : 0 < y) (hyz : y ≤ z) :
    apThreeRankLocalOffDiagonal C 0 y z ≤
      8 * (1 / ((C : ℝ) * y)) * (1 / ((C : ℝ) * z)) := by
  unfold apThreeRankLocalOffDiagonal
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
