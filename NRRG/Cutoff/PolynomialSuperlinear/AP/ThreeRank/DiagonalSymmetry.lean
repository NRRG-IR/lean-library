import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.MassPartition
import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Positivity

/-!
# Symmetry and positivity of the three-rank mass partition

The two diagonal/off-diagonal classes have exactly equal mass, because
exchanging the ordered-pair factors preserves the support and the product.
Consequently only two distinct three-rank masses need separate bounds.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

private theorem apPairSupport_swap {K : ℕ}
    (p q : Fin K × Fin K) :
    apPairSupport p q = apPairSupport q p := by
  unfold apPairSupport
  exact Finset.union_comm _ _

theorem apThreeRank_diagonal_masses_equal (C K : ℕ) :
    apThreeRankFirstDiagonalMass C K =
      apThreeRankSecondDiagonalMass C K := by
  classical
  unfold apThreeRankFirstDiagonalMass apThreeRankSecondDiagonalMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  -- The private term in the imported module is definitionally reducible.
  -- Keep the diagonal predicate on `p` on both sides: only the
  -- *weight factors* exchange order.
  change
    (if (apPairSupport p q).card = 3 ∧ p.1 = p.2 then
      rankErrorWeight C (fun _ => (0 : ℝ)) p *
        rankErrorWeight C (fun _ => (0 : ℝ)) q else 0) =
    (if (apPairSupport q p).card = 3 ∧ p.1 = p.2 then
      rankErrorWeight C (fun _ => (0 : ℝ)) q *
        rankErrorWeight C (fun _ => (0 : ℝ)) p else 0)
  rw [apPairSupport_swap q p]
  by_cases h : (apPairSupport p q).card = 3 ∧ p.1 = p.2
  · simp only [ite_eq_left h]
    exact mul_comm _ _
  · simp only [ite_eq_right h]


theorem apThreeRank_first_diagonal_nonneg (C K : ℕ) :
    0 ≤ apThreeRankFirstDiagonalMass C K := by
  classical
  unfold apThreeRankFirstDiagonalMass
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact rankErrorWeight_zero_mul_nonneg p q
  · exact le_refl 0

theorem apThreeRank_both_offdiagonal_nonneg (C K : ℕ) :
    0 ≤ apThreeRankBothOffDiagonalMass C K := by
  classical
  unfold apThreeRankBothOffDiagonalMass
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact rankErrorWeight_zero_mul_nonneg p q
  · exact le_refl 0

/-- The three-rank support mass has two, rather than three, independent components. -/
theorem apThreeRankMass_two_component_formula (C K : ℕ) :
    apSupportClassWeight C K 3 =
      2 * apThreeRankFirstDiagonalMass C K +
        apThreeRankBothOffDiagonalMass C K := by
  rw [apThreeRankMass_exact_partition,
    ← apThreeRank_diagonal_masses_equal C K]
  ring

end
end NRRGProportionalCutoff
