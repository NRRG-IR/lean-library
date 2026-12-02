import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.FiberWeightedEvaluation

/-!
# Global six-product envelope for three-rank AP interactions

The exact canonical-fiber formula implies a uniform local upper envelope.
Summing that envelope over increasing triples gives a global estimate
without changing the underlying support partition.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Each closed-form canonical triple contribution is bounded by six
copies of the product of the reciprocal weights at its two largest ranks. -/
theorem apThreeRank_closed_local_le_six {C K : ℕ}
    (a b c : Fin K) (hC : 0 < C) (hab : a < b) (hbc : b < c) :
    2 * (1 / ((C : ℝ) * ((c.val : ℝ) + 1))) ^ 2 +
      4 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((c.val : ℝ) + 1))) ≤
      6 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((c.val : ℝ) + 1))) := by
  rw [← apThreeRankActualSixCross_closed a b c hab hbc]
  exact apThreeRankActualSixCross_le_six a b c hC hab hbc

/-- The complete descending three-rank AP mass is controlled by the
six-product envelope summed over all canonical increasing triples. -/
theorem apThreeRank_product_global_le_six (C K : ℕ) (hC : 0 < C) :
    (∑ t ∈ apThreeRankDescendingInteractions K,
      apThreeRankProductWeight C t) ≤
      ∑ s ∈ apThreeRankIncreasingTriples K,
        6 * (1 / ((C : ℝ) * ((s.2.1.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((s.2.2.val : ℝ) + 1))) := by
  rw [apThreeRank_product_global_closed]
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨hab, hbc⟩ :=
    (mem_apThreeRankIncreasingTriples_iff s.1 s.2.1 s.2.2).mp hs
  exact apThreeRank_closed_local_le_six s.1 s.2.1 s.2.2 hC hab hbc

end
end NRRGProportionalCutoff
