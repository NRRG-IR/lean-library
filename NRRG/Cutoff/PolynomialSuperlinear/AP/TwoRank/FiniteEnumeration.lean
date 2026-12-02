import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.WeightAggregate

/-!
# Exact finite enumeration of the two-rank nonzero interactions

There are three nonzero ordered-pair weights for two ranks `a < b`:
`(a,a)`, `(b,b)`, and `(b,a)`. Of the nine ordered interactions
between these three pairs, exactly two have singleton support:
`((a,a),(a,a))` and `((b,b),(b,b))`.

This module proves the corresponding nine-term algebraic enumeration.
Identifying the enumeration with the unrestricted `apTwoRankLocalMass`
remains a separate support-restriction theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Three possible nonzero weights, indexed by a finite type. -/
def apTwoRankTripleWeight (x y : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then x else y

/-- The singleton-support interactions among the nine possible pairs. -/
def apTwoRankSingletonInteraction (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)

open scoped Classical in
/-- Exact enumeration of all nine interactions, omitting the two singleton terms. -/
theorem apTwoRank_nine_interactions (x y : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      if apTwoRankSingletonInteraction i j then (0 : ℝ)
      else apTwoRankTripleWeight x y i * apTwoRankTripleWeight x y j) =
      4 * x * y + 3 * y ^ 2 := by
  classical
  simp [Fin.sum_univ_succ, apTwoRankSingletonInteraction,
    apTwoRankTripleWeight]
  ring

open scoped Classical in
/-- The nine-interaction enumeration for the actual zero-score weights. -/
theorem apTwoRank_nine_interactions_weights {C K : ℕ}
    (a b : Fin K) (_hab : a < b) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      if apTwoRankSingletonInteraction i j then (0 : ℝ)
      else
        apTwoRankTripleWeight
          (1 / ((C : ℝ) * ((a.val : ℝ) + 1)))
          (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) i *
        apTwoRankTripleWeight
          (1 / ((C : ℝ) * ((a.val : ℝ) + 1)))
          (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) j) =
      4 * (1 / ((C : ℝ) * ((a.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) +
      3 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) ^ 2 := by
  exact apTwoRank_nine_interactions _ _

end
end NRRGProportionalCutoff
