import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.WeightTable

/-!
# Explicit nonzero interactions on a two-rank support

For `a < b`, the only nonzero zero-score weights among the four
ordered pairs on `{a,b}` occur at `(a,a)`, `(b,b)`, and `(b,a)`.
This module verifies that the relevant diagonal/descending interactions
have support exactly `{a,b}`, and evaluates their products.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The two distinct diagonal pairs jointly use exactly two ranks. -/
theorem apPairSupport_distinct_diagonals {K : ℕ} (a b : Fin K)
    (_hab : a < b) :
    apPairSupport (a, a) (b, b) = ({a, b} : Finset (Fin K)) := by
  simp [apPairSupport, Finset.pair_comm]

/-- A descending pair and the upper diagonal pair use exactly two ranks. -/
theorem apPairSupport_descending_upper {K : ℕ} (a b : Fin K)
    (_hab : a < b) :
    apPairSupport (b, a) (b, b) = ({a, b} : Finset (Fin K)) := by
  simp [apPairSupport, Finset.pair_comm]

/-- Two descending pairs also have exactly two-rank support. -/
theorem apPairSupport_descending_descending {K : ℕ} (a b : Fin K)
    (_hab : a < b) :
    apPairSupport (b, a) (b, a) = ({a, b} : Finset (Fin K)) := by
  simp [apPairSupport, Finset.pair_comm]

/-- The interaction of the two diagonal pairs has an explicit reciprocal product. -/
theorem rankErrorWeight_zero_diagonals_mul {C K : ℕ} (a b : Fin K) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (a, a) *
      rankErrorWeight C (fun _ => (0 : ℝ)) (b, b) =
    (1 / ((C : ℝ) * ((a.val : ℝ) + 1))) *
      (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) := by
  rw [rankErrorWeight_zero_diagonal, rankErrorWeight_zero_diagonal]
  ring

/-- The upper diagonal and descending pair have equal zero-score weights. -/
theorem rankErrorWeight_zero_upper_eq_descending {C K : ℕ} (a b : Fin K)
    (hab : a < b) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (b, b) =
      rankErrorWeight C (fun _ => (0 : ℝ)) (b, a) := by
  rw [rankErrorWeight_zero_diagonal, rankErrorWeight_zero_descending a b hab]

/-- The descending pair contributes the square of the upper reciprocal rank. -/
theorem rankErrorWeight_zero_descending_square {C K : ℕ} (a b : Fin K)
    (hab : a < b) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (b, a) *
      rankErrorWeight C (fun _ => (0 : ℝ)) (b, a) =
    (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) ^ 2 := by
  rw [rankErrorWeight_zero_descending a b hab]
  ring

end
end NRRGProportionalCutoff
