import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.MiddleRankSum

/-!
# Summation over the largest rank

The nested three-rank six-product envelope is bounded by `6*K/C²`.
This theorem is stated for natural-number ranks, avoiding any assumptions
about the representation of canonical triples as `Fin K` tuples.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The fully nested three-rank envelope grows at most linearly in `K`. -/
theorem apThreeRank_largest_rank_sum_le (C K : ℕ) (hC : 0 < C) :
    (∑ c ∈ Finset.range K,
      ∑ b ∈ Finset.range c,
        ∑ _a ∈ Finset.range b,
          6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
            (1 / ((C : ℝ) * ((c : ℝ) + 1)))) ≤
      (K : ℝ) * (6 * (1 / ((C : ℝ) ^ 2))) := by
  calc
    _ ≤ ∑ _c ∈ Finset.range K,
          6 * (1 / ((C : ℝ) ^ 2)) := by
            apply Finset.sum_le_sum
            intro c hc
            exact apThreeRank_middle_rank_sum_le_uniform C c hC
    _ = (K : ℝ) * (6 * (1 / ((C : ℝ) ^ 2))) := by
      simp

/-- Equivalent conventional presentation of the bound. -/
theorem apThreeRank_largest_rank_sum_le_six_div (C K : ℕ)
    (hC : 0 < C) :
    (∑ c ∈ Finset.range K,
      ∑ b ∈ Finset.range c,
        ∑ _a ∈ Finset.range b,
          6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
            (1 / ((C : ℝ) * ((c : ℝ) + 1)))) ≤
      6 * (K : ℝ) / (C : ℝ) ^ 2 := by
  calc
    _ ≤ (K : ℝ) * (6 * (1 / ((C : ℝ) ^ 2))) :=
      apThreeRank_largest_rank_sum_le C K hC
    _ = 6 * (K : ℝ) / (C : ℝ) ^ 2 := by ring

end
end NRRGProportionalCutoff
