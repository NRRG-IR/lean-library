import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.MultiplicityKernel

/-!
# Exact smallest-rank multiplicity and its cancellation

For fixed middle and largest ranks `b < c`, the smallest rank ranges
through `Finset.range b`. Since the envelope is independent of that
smallest rank, its sum is exactly `b` times the envelope kernel.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Summing a constant over the possible smallest ranks produces the
exact multiplicity `b`. -/
theorem apThreeRank_smallest_rank_sum_eq (C b c : ℕ) :
    (∑ _a ∈ Finset.range b,
        6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1)))) =
      (b : ℝ) *
        (6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1)))) := by
  simp

/-- The entire smallest-rank sum is bounded by one reciprocal
largest-rank kernel, independently of the middle rank. -/
theorem apThreeRank_smallest_rank_sum_le (C b c : ℕ)
    (hC : 0 < C) :
    (∑ _a ∈ Finset.range b,
        6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1)))) ≤
      6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1))) := by
  rw [apThreeRank_smallest_rank_sum_eq]
  exact apThreeRank_multiplicity_kernel_le C b c hC

end
end NRRGProportionalCutoff
