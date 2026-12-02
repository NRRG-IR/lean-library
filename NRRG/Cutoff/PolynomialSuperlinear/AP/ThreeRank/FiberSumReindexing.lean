import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.FiberPartition

/-!
# Weighted reindexing over canonical three-rank fibers

The finite global sum of any real-valued interaction weight equals the
sum of its six-interaction fiber sums. No AP-specific weight assumption
is required.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Reindex any real-valued weight over descending three-rank interactions
as a sum of the corresponding canonical fiber sums. -/
theorem apThreeRank_sum_eq_sum_fibers {K : ℕ}
    (w : ((Fin K × Fin K) × (Fin K × Fin K)) → ℝ) :
    ∑ t ∈ apThreeRankDescendingInteractions K, w t =
      ∑ s ∈ apThreeRankIncreasingTriples K,
        ∑ t ∈ apThreeRankDescendingFiber s.1 s.2.1 s.2.2, w t := by
  classical
  rw [apThreeRank_global_eq_biUnion_fibers]
  apply Finset.sum_biUnion
  intro s hs t ht hst
  obtain ⟨hs₁, hs₂⟩ :=
    (mem_apThreeRankIncreasingTriples_iff s.1 s.2.1 s.2.2).mp hs
  obtain ⟨ht₁, ht₂⟩ :=
    (mem_apThreeRankIncreasingTriples_iff t.1 t.2.1 t.2.2).mp ht
  exact apThreeRank_fibers_disjoint
    s.1 s.2.1 s.2.2 t.1 t.2.1 t.2.2
    hs₁ hs₂ ht₁ ht₂ hst

end
end NRRGProportionalCutoff
