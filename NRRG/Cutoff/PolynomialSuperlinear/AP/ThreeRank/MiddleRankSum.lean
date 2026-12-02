import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.MultiplicitySum

/-!
# Summation over the middle rank

After summing over the smallest rank, the remaining kernel is bounded
independently of the middle rank. Summing over all `b < c` therefore
costs only the multiplicity `c`.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- At fixed largest rank `c`, the nested smallest- and middle-rank
six-product envelope is at most `c` times the largest-rank kernel. -/
theorem apThreeRank_middle_rank_sum_le (C c : ℕ) (hC : 0 < C) :
    (∑ b ∈ Finset.range c,
      ∑ _a ∈ Finset.range b,
        6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1)))) ≤
      (c : ℝ) * (6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1)))) := by
  calc
    (∑ b ∈ Finset.range c,
      ∑ _a ∈ Finset.range b,
        6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1))))
      ≤ ∑ _b ∈ Finset.range c,
          6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1))) := by
            apply Finset.sum_le_sum
            intro b hb
            exact apThreeRank_smallest_rank_sum_le C b c hC
    _ = (c : ℝ) * (6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1)))) := by
      simp

/-- The multiplicity `c` also cancels against the largest-rank
reciprocal, giving a uniform bound `6 / C²` per largest rank. -/
theorem apThreeRank_middle_rank_sum_le_uniform (C c : ℕ) (hC : 0 < C) :
    (∑ b ∈ Finset.range c,
      ∑ _a ∈ Finset.range b,
        6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1)))) ≤
      6 * (1 / ((C : ℝ) ^ 2)) := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  calc
    _ ≤ (c : ℝ) * (6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1)))) :=
      apThreeRank_middle_rank_sum_le C c hC
    _ ≤ ((c : ℝ) + 1) * (6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1)))) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · positivity
    _ = 6 * (1 / ((C : ℝ) ^ 2)) := by
      have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
      field_simp

end
end NRRGProportionalCutoff
