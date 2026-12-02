import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalSharpBound

/-!
# Aggregated three-rank diagonal estimate

The two diagonal support classes have equal mass. Their combined contribution
is therefore bounded by twice the exact unrestricted diagonal envelope.
The only remaining contribution to the three-rank support mass is the class
in which both ordered pairs are off-diagonal.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Both diagonal three-rank classes are controlled by the same harmonic envelope. -/
theorem apThreeRank_diagonal_sum_harmonic_bound
    (C K : ℕ) (hC : 0 < C) :
    apThreeRankFirstDiagonalMass C K +
        apThreeRankSecondDiagonalMass C K ≤
      2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
        ((K : ℝ) / (C : ℝ))) := by
  have h₁ := apThreeRank_first_diagonal_harmonic_bound C K hC
  have h₂ := apThreeRank_second_diagonal_harmonic_bound C K hC
  linarith

/-- A quantitative reduction of the full three-rank mass to its
    overlapping off-diagonal contribution. -/
theorem apThreeRankMass_le_offdiagonal_add_harmonic
    (C K : ℕ) (hC : 0 < C) :
    apSupportClassWeight C K 3 ≤
      apThreeRankBothOffDiagonalMass C K +
        2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
          ((K : ℝ) / (C : ℝ))) := by
  rw [apThreeRankMass_exact_partition]
  have h := apThreeRank_diagonal_sum_harmonic_bound C K hC
  linarith

/-- The same reduction, with the two diagonal masses combined by symmetry. -/
theorem apThreeRankMass_le_offdiagonal_add_twice_first
    (C K : ℕ) :
    apSupportClassWeight C K 3 ≤
      apThreeRankBothOffDiagonalMass C K +
        2 * apFirstDiagonalDoubleMass C K := by
  rw [apThreeRankMass_two_component_formula]
  have h := apThreeRank_first_diagonal_le_double C K
  linarith

end
end NRRGProportionalCutoff
