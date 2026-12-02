import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.LargestRankSum
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.GlobalSixEnvelope

/-!
# Reindexing canonical increasing triples as iterated finite sums

The triple-support envelope is expressed as a nested sum over `Fin K`.
The subsequent step will transfer the three bounded `Fin` sums to
natural-number ranges and apply the established largest-rank estimate.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- A canonical increasing-triple sum can be evaluated by successive
summation over its three rank coordinates. -/
theorem apThreeRank_increasing_triples_sum_nested {K : ℕ}
    (f : Fin K → Fin K → Fin K → ℝ) :
    (∑ s ∈ apThreeRankIncreasingTriples K,
      f s.1 s.2.1 s.2.2) =
    ∑ c : Fin K, ∑ b : Fin K, ∑ a : Fin K,
      if a < b ∧ b < c then f a b c else 0 := by
  classical
  simp only [apThreeRankIncreasingTriples, Finset.sum_filter]
  calc
    (∑ t : Fin K × Fin K × Fin K,
        if t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
          f t.1 t.2.1 t.2.2 else 0) =
      ∑ a : Fin K, ∑ b : Fin K, ∑ c : Fin K,
        if a < b ∧ b < c then f a b c else 0 := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ b : Fin K, ∑ a : Fin K, ∑ c : Fin K,
          if a < b ∧ b < c then f a b c else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ b : Fin K, ∑ c : Fin K, ∑ a : Fin K,
          if a < b ∧ b < c then f a b c else 0 := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_comm]
    _ = ∑ c : Fin K, ∑ b : Fin K, ∑ a : Fin K,
          if a < b ∧ b < c then f a b c else 0 := by
            rw [Finset.sum_comm]

/-- The global descending mass is bounded by a nested `Fin`-indexed
sum, making the remaining range conversion explicit. -/
theorem apThreeRank_product_global_le_nested_fin (C K : ℕ)
    (hC : 0 < C) :
    (∑ t ∈ apThreeRankDescendingInteractions K,
      apThreeRankProductWeight C t) ≤
    ∑ c : Fin K, ∑ b : Fin K, ∑ a : Fin K,
      if a < b ∧ b < c then
        6 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c.val : ℝ) + 1)))
      else 0 := by
  calc
    _ ≤ ∑ s ∈ apThreeRankIncreasingTriples K,
        6 * (1 / ((C : ℝ) * ((s.2.1.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((s.2.2.val : ℝ) + 1))) :=
      apThreeRank_product_global_le_six C K hC
    _ = _ := apThreeRank_increasing_triples_sum_nested
      (fun _ b c =>
        6 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c.val : ℝ) + 1))))

end
end NRRGProportionalCutoff
