import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.Envelope

/-!
# Harmonic-square bound for the two-rank AP support class

The increasing-pair sum of nonnegative reciprocal-rank products is
bounded by the full Cartesian product, which factors as a square.
This is a finite inequality, with no asymptotic assumptions on K.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

private def twoRankReciprocal (C : ℕ) {K : ℕ} (a : Fin K) : ℝ :=
  1 / ((C : ℝ) * ((a.val : ℝ) + 1))

private theorem twoRankReciprocal_nonneg (C : ℕ) {K : ℕ} (a : Fin K) :
    0 ≤ twoRankReciprocal C a := by
  unfold twoRankReciprocal
  positivity

/-- Restricting the nonnegative product sum to increasing pairs
cannot exceed the full Cartesian product sum. -/
theorem apTwoRank_increasing_products_le_square (C K : ℕ) :
    (∑ p ∈ apTwoRankIncreasingPairs K,
        twoRankReciprocal C p.1 * twoRankReciprocal C p.2) ≤
      (∑ a : Fin K, twoRankReciprocal C a) ^ 2 := by
  classical
  have hsubset : apTwoRankIncreasingPairs K ⊆
      (Finset.univ : Finset (Fin K × Fin K)) := Finset.subset_univ _
  have hle :
      (∑ p ∈ apTwoRankIncreasingPairs K,
          twoRankReciprocal C p.1 * twoRankReciprocal C p.2) ≤
        ∑ p : Fin K × Fin K,
          twoRankReciprocal C p.1 * twoRankReciprocal C p.2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro p hp _
    exact mul_nonneg (twoRankReciprocal_nonneg C p.1)
      (twoRankReciprocal_nonneg C p.2)
  calc
    _ ≤ ∑ p : Fin K × Fin K,
          twoRankReciprocal C p.1 * twoRankReciprocal C p.2 := hle
    _ = (∑ a : Fin K, twoRankReciprocal C a) *
          (∑ b : Fin K, twoRankReciprocal C b) := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          ring
    _ = (∑ a : Fin K, twoRankReciprocal C a) ^ 2 := by ring

/-- A finite harmonic-square upper bound for the entire two-rank class. -/
theorem apSupportClassWeight_two_harmonic_square (C K : ℕ) (hC : 0 < C) :
    apSupportClassWeight C K 2 ≤
      7 * (∑ a : Fin K,
        1 / ((C : ℝ) * ((a.val : ℝ) + 1))) ^ 2 := by
  calc
    apSupportClassWeight C K 2 ≤
        ∑ p ∈ apTwoRankIncreasingPairs K,
          7 * twoRankReciprocal C p.1 * twoRankReciprocal C p.2 := by
            simpa only [twoRankReciprocal] using
              apSupportClassWeight_two_seven_envelope C K hC
    _ = 7 * (∑ p ∈ apTwoRankIncreasingPairs K,
          twoRankReciprocal C p.1 * twoRankReciprocal C p.2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            ring
    _ ≤ 7 * (∑ a : Fin K, twoRankReciprocal C a) ^ 2 := by
          exact mul_le_mul_of_nonneg_left
            (apTwoRank_increasing_products_le_square C K) (by norm_num)
    _ = 7 * (∑ a : Fin K,
          1 / ((C : ℝ) * ((a.val : ℝ) + 1))) ^ 2 := rfl

end
end NRRGProportionalCutoff
