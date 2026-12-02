import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.OrientationMass

/-!
# Transposition symmetry of three-rank orientation masses

Swapping the two ordered pairs interchanges the mixed orientations 12 and 21.
The four-orientation partition therefore reduces to three distinct masses.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The two mixed-coordinate orientations have identical total weight. -/
theorem apThreeRank_mixed_orientation_masses_equal (C K : ℕ) :
    apThreeRankOrientationMass C K ⟨1, by decide⟩ =
      apThreeRankOrientationMass C K ⟨2, by decide⟩ := by
  classical
  unfold apThreeRankOrientationMass
  simp only [reduceCtorEq, ↓reduceIte]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  have hs : apPairSupport p q = apPairSupport q p := by
    unfold apPairSupport
    exact Finset.union_comm _ _
  rw [hs]
  simp [and_comm, and_left_comm, and_assoc, eq_comm, mul_comm]

/-- An exact three-component formula, eliminating one redundant mixed orientation. -/
theorem apThreeRank_offdiagonal_three_orientation_formula (C K : ℕ) :
    apThreeRankBothOffDiagonalMass C K =
      apThreeRankOrientationMass C K ⟨0, by decide⟩ +
      2 * apThreeRankOrientationMass C K ⟨1, by decide⟩ +
      apThreeRankOrientationMass C K ⟨3, by decide⟩ := by
  rw [apThreeRank_offdiagonal_four_orientation_partition,
    ← apThreeRank_mixed_orientation_masses_equal C K]
  ring

/-- The full three-rank mass has four independent components: one diagonal,
    two same-coordinate orientations, and one doubled mixed orientation. -/
theorem apThreeRankMass_orientation_reduction (C K : ℕ) :
    apSupportClassWeight C K 3 =
      2 * apThreeRankFirstDiagonalMass C K +
      apThreeRankOrientationMass C K ⟨0, by decide⟩ +
      2 * apThreeRankOrientationMass C K ⟨1, by decide⟩ +
      apThreeRankOrientationMass C K ⟨3, by decide⟩ := by
  rw [apThreeRankMass_two_component_formula,
    apThreeRank_offdiagonal_three_orientation_formula]
  ring

/-- Each orientation has nonnegative mass. -/
theorem apThreeRank_orientation_nonneg (C K : ℕ) (i : Fin 4) :
    0 ≤ apThreeRankOrientationMass C K i := by
  classical
  unfold apThreeRankOrientationMass
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro q _
  split_ifs <;> first
    | exact rankErrorWeight_zero_mul_nonneg p q
    | exact le_refl 0

end
end NRRGProportionalCutoff
