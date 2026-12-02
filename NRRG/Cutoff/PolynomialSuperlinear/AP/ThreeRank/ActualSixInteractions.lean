import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.CorrectedLocalEnumeration
import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.WeightTable

/-!
# Exact three-rank cross interactions using the actual AP rank weights

For a < b < c in Fin K, the three active strictly descending pairs are
(b,a), (c,a), (c,b). This module evaluates their six ordered cross
products directly in terms of `rankErrorWeight`, rather than treating
reciprocal weights as abstract variables.

The subsequent global reindexing remains a separate theorem.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The six cross-products among the three active descending rank pairs. -/
def apThreeRankActualSixCross (C : ℕ) {K : ℕ}
    (a b c : Fin K) : ℝ :=
  let u := rankErrorWeight C (fun _ => (0 : ℝ)) (b, a)
  let v := rankErrorWeight C (fun _ => (0 : ℝ)) (c, a)
  let w := rankErrorWeight C (fun _ => (0 : ℝ)) (c, b)
  (u * v + v * u) + (v * w + w * v) + (u * w + w * u)

/-- Exact six-interaction evaluation with the original AP weights. -/
theorem apThreeRankActualSixCross_eq {C K : ℕ}
    (a b c : Fin K) (hab : a < b) (hbc : b < c) :
    apThreeRankActualSixCross C a b c =
      apThreeRankSixCrossMass C ((b.val : ℝ) + 1) ((c.val : ℝ) + 1) := by
  have hac : a < c := lt_trans hab hbc
  unfold apThreeRankActualSixCross apThreeRankSixCrossMass
    apThreeRankActiveWeight
  rw [rankErrorWeight_zero_descending a b hab,
      rankErrorWeight_zero_descending a c hac,
      rankErrorWeight_zero_descending b c hbc]
  ring

/-- The exact six-interaction formula, expressed directly through the
    one-based ranks of b and c. -/
theorem apThreeRankActualSixCross_closed {C K : ℕ}
    (a b c : Fin K) (hab : a < b) (hbc : b < c) :
    apThreeRankActualSixCross C a b c =
      2 * (1 / ((C : ℝ) * ((c.val : ℝ) + 1))) ^ 2 +
      4 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((c.val : ℝ) + 1))) := by
  rw [apThreeRankActualSixCross_eq a b c hab hbc,
    apThreeRankSixCrossMass_eq]
  rfl

/-- A sharp local bound on the six actual AP interactions. -/
theorem apThreeRankActualSixCross_le_six {C K : ℕ}
    (a b c : Fin K) (hC : 0 < C) (hab : a < b) (hbc : b < c) :
    apThreeRankActualSixCross C a b c ≤
      6 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((c.val : ℝ) + 1))) := by
  rw [apThreeRankActualSixCross_eq a b c hab hbc]
  apply apThreeRankSixCrossMass_le_six C
    ((b.val : ℝ) + 1) ((c.val : ℝ) + 1) hC
  · positivity
  · have h : b.val ≤ c.val := Nat.le_of_lt hbc
    exact_mod_cast (show b.val + 1 ≤ c.val + 1 by omega)

end
end NRRGProportionalCutoff
