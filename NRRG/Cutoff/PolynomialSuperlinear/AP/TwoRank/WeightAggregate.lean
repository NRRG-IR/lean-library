import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.InteractionTerms

/-!
# Algebraic aggregation of the nonzero two-rank weights

For distinct ranks `a < b`, the three nonzero zero-score weights among
ordered pairs supported on `{a,b}` are the diagonal weights at `a` and `b`
and the descending weight `(b,a)`. Their squared aggregate, with the two
singleton contributions removed, has the exact expression `4*x*y + 3*y^2`.

This module proves the algebraic weight identity. Identifying this expression
with `apTwoRankLocalMass` requires a separate finite-support enumeration.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The basic three-weight identity, removing the two singleton classes. -/
theorem apTwoRank_three_weight_identity (x y : ℝ) :
    (x + y + y) ^ 2 - x ^ 2 - y ^ 2 =
      4 * x * y + 3 * y ^ 2 := by
  ring

/-- Algebraic identity for the three nonzero zero-score weights. -/
theorem apTwoRank_zero_weight_aggregate {C K : ℕ} (a b : Fin K)
    (hab : a < b) :
    (rankErrorWeight C (fun _ => (0 : ℝ)) (a, a) +
        rankErrorWeight C (fun _ => (0 : ℝ)) (b, b) +
        rankErrorWeight C (fun _ => (0 : ℝ)) (b, a)) ^ 2 -
      (rankErrorWeight C (fun _ => (0 : ℝ)) (a, a)) ^ 2 -
      (rankErrorWeight C (fun _ => (0 : ℝ)) (b, b)) ^ 2 =
    4 * (1 / ((C : ℝ) * ((a.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) +
      3 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) ^ 2 := by
  rw [rankErrorWeight_zero_diagonal, rankErrorWeight_zero_diagonal,
    rankErrorWeight_zero_descending a b hab]
  ring

/-- The resulting aggregate is nonnegative. -/
theorem apTwoRank_zero_weight_aggregate_nonneg {C K : ℕ}
    (a b : Fin K) :
    0 ≤ 4 * (1 / ((C : ℝ) * ((a.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) +
      3 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) ^ 2 := by
  positivity

end
end NRRGProportionalCutoff
