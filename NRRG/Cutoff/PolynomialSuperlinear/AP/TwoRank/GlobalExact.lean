import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.SurjectiveRepresentatives

/-!
# Global exact evaluation of the two-rank AP support class

The increasing-pair support map is a bijection onto the two-element
subsets of `Fin K`. Reindexing the exact support partition gives the
closed finite formula for the support-cardinality-two contribution.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Reindexing the two-element-support mass by its unique increasing pair. -/
theorem apTwoRank_support_sum_eq_aggregate (C K : ℕ) :
    (∑ s ∈ apTwoRankSupports K, apExactSupportMass C K s) =
      apTwoRankAggregatedMass C K := by
  classical
  unfold apTwoRankAggregatedMass
  symm
  apply Finset.sum_bij (fun p hp => ({p.1, p.2} : Finset (Fin K)))
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact apTwoRank_increasing_pair_mem_supports p.1 p.2 hlt
  · intro p hp q hq heq
    exact apTwoRank_support_map_injective_on hp hq heq
  · intro s hs
    have hsurj : ∃ p ∈ apTwoRankIncreasingPairs K,
        ({p.1, p.2} : Finset (Fin K)) = s := by
      exact apTwoRank_support_map_surjective s hs
    rcases hsurj with ⟨p, hp, hps⟩
    refine ⟨p, hp, ?_⟩
    exact hps
  · intro p hp
    exact (apExactSupportMass_pair C K p.1 p.2).symm

/-- The cardinality-two class is precisely the increasing-pair aggregate. -/
theorem apSupportClassWeight_two_eq_aggregate (C K : ℕ) :
    apSupportClassWeight C K 2 = apTwoRankAggregatedMass C K := by
  rw [apSupportClassWeight_two_partition, apTwoRank_support_sum_eq_aggregate]

/-- Global exact formula for the two-rank contribution to AP's second moment. -/
theorem apSupportClassWeight_two_exact (C K : ℕ) :
    apSupportClassWeight C K 2 =
      ∑ p ∈ apTwoRankIncreasingPairs K,
        (4 * (1 / ((C : ℝ) * ((p.1.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((p.2.val : ℝ) + 1))) +
         3 * (1 / ((C : ℝ) * ((p.2.val : ℝ) + 1))) ^ 2) := by
  rw [apSupportClassWeight_two_eq_aggregate, apTwoRankAggregatedMass_exact]

end
end NRRGProportionalCutoff
