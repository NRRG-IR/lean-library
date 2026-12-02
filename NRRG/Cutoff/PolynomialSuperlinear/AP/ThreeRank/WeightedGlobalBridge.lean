import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.FiberSumReindexing
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.ActualSixInteractions

/-!
# Global AP-weight reindexing and local-to-global transfer

The canonical partition applies to the actual AP rank-error products.
The second theorem isolates the exact local six-term evaluation as an
explicit hypothesis, permitting the global identity to be obtained without
any further combinatorial enumeration.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The product of two AP rank-error weights at the zero relevance vector. -/
def apThreeRankProductWeight (C : ℕ) {K : ℕ}
    (t : (Fin K × Fin K) × (Fin K × Fin K)) : ℝ :=
  rankErrorWeight C (fun _ => (0 : ℝ)) t.1 *
    rankErrorWeight C (fun _ => (0 : ℝ)) t.2

/-- Exact global reindexing for the actual AP weight products. -/
theorem apThreeRank_product_global_reindex (C K : ℕ) :
    ∑ t ∈ apThreeRankDescendingInteractions K,
        apThreeRankProductWeight C t =
      ∑ s ∈ apThreeRankIncreasingTriples K,
        ∑ t ∈ apThreeRankDescendingFiber s.1 s.2.1 s.2.2,
          apThreeRankProductWeight C t := by
  exact apThreeRank_sum_eq_sum_fibers (apThreeRankProductWeight C)

/-- Once the local six-interaction identity is established, the exact
closed global three-rank expression follows by finite reindexing. -/
theorem apThreeRank_product_global_closed_of_local (C K : ℕ)
    (hlocal : ∀ a b c : Fin K, a < b → b < c →
      (∑ t ∈ apThreeRankDescendingFiber a b c,
        apThreeRankProductWeight C t) =
        apThreeRankActualSixCross C a b c) :
    ∑ t ∈ apThreeRankDescendingInteractions K,
        apThreeRankProductWeight C t =
      ∑ s ∈ apThreeRankIncreasingTriples K,
        (2 * (1 / ((C : ℝ) * ((s.2.2.val : ℝ) + 1))) ^ 2 +
         4 * (1 / ((C : ℝ) * ((s.2.1.val : ℝ) + 1))) *
           (1 / ((C : ℝ) * ((s.2.2.val : ℝ) + 1)))) := by
  rw [apThreeRank_product_global_reindex]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hab, hbc⟩ :=
    (mem_apThreeRankIncreasingTriples_iff s.1 s.2.1 s.2.2).mp hs
  rw [hlocal s.1 s.2.1 s.2.2 hab hbc,
    apThreeRankActualSixCross_closed s.1 s.2.1 s.2.2 hab hbc]

end
end NRRGProportionalCutoff
