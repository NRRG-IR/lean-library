import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.ExactEvaluation

/-!
# Exact aggregation of the two-rank local AP mass

This theorem sums the previously established exact local formula over
all strictly increasing pairs of ranks. The subsequent identification
of this sum with `apSupportClassWeight C K 2` is a separate combinatorial
partition statement.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- All two-element rank supports, represented by their unique increasing pair. -/
def apTwoRankIncreasingPairs (K : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter (fun p : Fin K × Fin K => p.1 < p.2)

/-- Aggregate local AP mass over the increasing representatives. -/
def apTwoRankAggregatedMass (C K : ℕ) : ℝ :=
  ∑ p ∈ apTwoRankIncreasingPairs K,
    apTwoRankLocalMass C K p.1 p.2

/-- Exact finite evaluation of the aggregated two-rank mass. -/
theorem apTwoRankAggregatedMass_exact (C K : ℕ) :
    apTwoRankAggregatedMass C K =
      ∑ p ∈ apTwoRankIncreasingPairs K,
        (4 * (1 / ((C : ℝ) * ((p.1.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((p.2.val : ℝ) + 1))) +
         3 * (1 / ((C : ℝ) * ((p.2.val : ℝ) + 1))) ^ 2) := by
  classical
  unfold apTwoRankAggregatedMass
  apply Finset.sum_congr rfl
  intro p hp
  have hlt : p.1 < p.2 :=
    (Finset.mem_filter.mp hp).2
  exact apTwoRankLocalMass_exact p.1 p.2 hlt

end
end NRRGProportionalCutoff
