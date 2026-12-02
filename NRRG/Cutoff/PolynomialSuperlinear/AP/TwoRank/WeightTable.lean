import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.CoordinateMass

/-!
# Oriented weights on a two-rank support

For distinct ranks `a < b`, only three of the four ordered pairs
`(a,a)`, `(b,b)`, `(a,b)`, `(b,a)` can have nonzero zero-score weight.
This orientation reduction is the first step toward a closed local-mass formula.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A strictly increasing ordered pair has zero zero-score error weight. -/
theorem rankErrorWeight_zero_of_lt {C K : ℕ} (a b : Fin K)
    (hab : a < b) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (a, b) = 0 := by
  have hne : a ≠ b := ne_of_lt hab
  have hnle : ¬ b ≤ a := not_le.mpr hab
  simp [rankErrorWeight, hne, hnle]

/-- The decreasing ordered pair has exactly its reciprocal-rank weight. -/
theorem rankErrorWeight_zero_descending {C K : ℕ} (a b : Fin K)
    (hab : a < b) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (b, a) =
      -(1 / ((C : ℝ) * ((b.val : ℝ) + 1))) := by
  have hne : b ≠ a := ne_of_gt hab
  have hle : a ≤ b := le_of_lt hab
  simp [rankErrorWeight, hne, hle]

/-- The diagonal weight at any rank is its negative reciprocal-rank weight. -/
theorem rankErrorWeight_zero_diagonal {C K : ℕ} (a : Fin K) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (a, a) =
      -(1 / ((C : ℝ) * ((a.val : ℝ) + 1))) := by
  simp [rankErrorWeight]

/-- An increasing pair and a diagonal pair already have two-rank support. -/
theorem apPairSupport_increasing_diagonal {K : ℕ} (a b : Fin K)
    (_hab : a < b) :
    apPairSupport (a, b) (a, a) = ({a, b} : Finset (Fin K)) := by
  simp [apPairSupport]

/-- A decreasing pair and a diagonal pair also have two-rank support. -/
theorem apPairSupport_decreasing_diagonal {K : ℕ} (a b : Fin K)
    (_hab : a < b) :
    apPairSupport (b, a) (a, a) = ({a, b} : Finset (Fin K)) := by
  simp [apPairSupport, Finset.pair_comm]

end
end NRRGProportionalCutoff
