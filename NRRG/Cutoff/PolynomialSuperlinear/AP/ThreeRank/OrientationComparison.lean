import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.OrientationSymmetry

/-!
# Componentwise domination in the three-rank AP decomposition

The exact orientation decomposition and nonnegativity imply that every
orientation mass is bounded by the off-diagonal three-rank mass, and that
the mixed orientation has twice its mass bounded by the same quantity.
These inequalities are independent of any asymptotic assumptions.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Every individual orientation is bounded by the entire off-diagonal mass. -/
theorem apThreeRank_orientation_le_offdiagonal (C K : ℕ) (i : Fin 4) :
    apThreeRankOrientationMass C K i ≤
      apThreeRankBothOffDiagonalMass C K := by
  have h0 := apThreeRank_orientation_nonneg C K (⟨0, by decide⟩ : Fin 4)
  have h1 := apThreeRank_orientation_nonneg C K (⟨1, by decide⟩ : Fin 4)
  have h2 := apThreeRank_orientation_nonneg C K (⟨2, by decide⟩ : Fin 4)
  have h3 := apThreeRank_orientation_nonneg C K (⟨3, by decide⟩ : Fin 4)
  rw [apThreeRank_offdiagonal_four_orientation_partition]
  have hi : i = (⟨0, by decide⟩ : Fin 4) ∨
      i = (⟨1, by decide⟩ : Fin 4) ∨
      i = (⟨2, by decide⟩ : Fin 4) ∨
      i = (⟨3, by decide⟩ : Fin 4) := by
    fin_cases i <;> simp
  rcases hi with h | h | h | h <;> subst i <;> linarith

/-- The doubled mixed-orientation mass fits inside the off-diagonal mass. -/
theorem apThreeRank_twice_mixed_le_offdiagonal (C K : ℕ) :
    2 * apThreeRankOrientationMass C K ⟨1, by decide⟩ ≤
      apThreeRankBothOffDiagonalMass C K := by
  rw [apThreeRank_offdiagonal_three_orientation_formula]
  have h0 := apThreeRank_orientation_nonneg C K (⟨0, by decide⟩ : Fin 4)
  have h3 := apThreeRank_orientation_nonneg C K (⟨3, by decide⟩ : Fin 4)
  linarith

/-- The complete three-rank mass dominates its off-diagonal component. -/
theorem apThreeRank_offdiagonal_le_total (C K : ℕ) :
    apThreeRankBothOffDiagonalMass C K ≤ apSupportClassWeight C K 3 := by
  rw [apThreeRankMass_two_component_formula]
  -- The diagonal mass is a nonnegative finite sum of nonnegative terms.
  have hn : 0 ≤ apThreeRankFirstDiagonalMass C K := by
    classical
    unfold apThreeRankFirstDiagonalMass
    apply Finset.sum_nonneg
    intro p _
    apply Finset.sum_nonneg
    intro q _
    split_ifs <;> first
      | exact rankErrorWeight_zero_mul_nonneg p q
      | exact le_refl 0
  linarith

end
end NRRGProportionalCutoff
