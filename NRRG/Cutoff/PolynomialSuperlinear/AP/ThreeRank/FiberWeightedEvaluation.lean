import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.FiberExplicitEnumeration

/-!
# Exact AP-weight evaluation of each canonical three-rank fiber

The explicit six-element enumeration gives the actual six AP rank-error
products. This discharges the local hypothesis of the global bridge and
establishes the unconditional global closed expression.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The AP interaction products over a canonical fiber are exactly the
six ordered cross-products of its three descending edges. -/
theorem apThreeRank_fiber_product_eq_six {C K : ℕ}
    (a b c : Fin K) (hab : a < b) (hbc : b < c) :
    (∑ t ∈ apThreeRankDescendingFiber a b c,
      apThreeRankProductWeight C t) =
      apThreeRankActualSixCross C a b c := by
  classical
  have hac : a < c := lt_trans hab hbc
  have hba : b ≠ a := ne_of_gt hab
  have hcb : c ≠ b := ne_of_gt hbc
  have hca : c ≠ a := ne_of_gt hac
  rw [apThreeRankDescendingFiber_eq_six a b c hab hbc]
  simp [Finset.sum_insert, apThreeRankProductWeight,
    apThreeRankActualSixCross, hba, hcb,
    ne_of_lt hab, ne_of_lt hbc,
    Prod.mk.injEq]
  ring

/-- Unconditional exact global three-rank descending AP interaction mass. -/
theorem apThreeRank_product_global_closed (C K : ℕ) :
    ∑ t ∈ apThreeRankDescendingInteractions K,
        apThreeRankProductWeight C t =
      ∑ s ∈ apThreeRankIncreasingTriples K,
        (2 * (1 / ((C : ℝ) * ((s.2.2.val : ℝ) + 1))) ^ 2 +
         4 * (1 / ((C : ℝ) * ((s.2.1.val : ℝ) + 1))) *
           (1 / ((C : ℝ) * ((s.2.2.val : ℝ) + 1)))) := by
  apply apThreeRank_product_global_closed_of_local
  intro a b c hab hbc
  exact apThreeRank_fiber_product_eq_six a b c hab hbc

end
end NRRGProportionalCutoff
