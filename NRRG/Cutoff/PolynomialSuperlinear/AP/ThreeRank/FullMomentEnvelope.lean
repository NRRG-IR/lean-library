import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalMomentContribution
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.OrientationEnvelope

/-!
# Complete three-rank AP moment: exact orientation decomposition and finite envelope

The descending interaction is only one portion of the both-off-diagonal
mass.  This module retains all four orientations and provides a valid,
though not asymptotically sharp, bound for the full three-rank contribution.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The full three-rank moment has an exact four-orientation expansion. -/
theorem apThreeRankMomentMass_four_orientations (C K : ℕ) :
    apThreeRankSamplingCoefficient C K * apSupportClassWeight C K 3 =
      apThreeRankDiagonalMomentContribution C K +
        apThreeRankSamplingCoefficient C K *
          (apThreeRankOrientationMass C K ⟨0, by decide⟩ +
           apThreeRankOrientationMass C K ⟨1, by decide⟩ +
           apThreeRankOrientationMass C K ⟨2, by decide⟩ +
           apThreeRankOrientationMass C K ⟨3, by decide⟩) := by
  rw [apThreeRankMomentMass_partition]
  rw [apThreeRank_offdiagonal_four_orientation_partition]

/-- A uniform envelope for the complete off-diagonal three-rank mass. -/
theorem apThreeRank_offdiagonal_le_Ksq_div_Csq (C K : ℕ)
    (hC : 0 < C) :
    apThreeRankBothOffDiagonalMass C K ≤
      ((K : ℝ) / (C : ℝ)) ^ 2 := by
  calc
    _ ≤ apSupportClassWeight C K 3 :=
      apThreeRank_offdiagonal_le_total C K
    _ ≤ (∑ p : Fin K × Fin K,
          rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 :=
      apSupportClassWeight_le_weightSquare C K 3
    _ = ((K : ℝ) / (C : ℝ)) ^ 2 := by
      rw [apUnrestrictedWeightSum_exact C K hC]
      ring

/-- Full three-rank mass bound, with the diagonal harmonic term retained. -/
theorem apThreeRankMass_le_square_add_harmonic (C K : ℕ)
    (hC : 0 < C) :
    apSupportClassWeight C K 3 ≤
      ((K : ℝ) / (C : ℝ)) ^ 2 +
        2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
          ((K : ℝ) / (C : ℝ))) := by
  have hdiag := apThreeRankMass_le_offdiagonal_add_harmonic C K hC
  have hoff := apThreeRank_offdiagonal_le_Ksq_div_Csq C K hC
  linarith

/-- Corresponding unconditional AP second-moment contribution bound. -/
theorem apThreeRankMomentMass_le_square_add_harmonic (C K : ℕ)
    (hC : 0 < C) :
    apThreeRankSamplingCoefficient C K * apSupportClassWeight C K 3 ≤
      apThreeRankSamplingCoefficient C K *
        (((K : ℝ) / (C : ℝ)) ^ 2 +
          2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
            ((K : ℝ) / (C : ℝ)))) := by
  exact mul_le_mul_of_nonneg_left
    (apThreeRankMass_le_square_add_harmonic C K hC)
    (apThreeRankSamplingCoefficient_nonneg C K)

end
end NRRGProportionalCutoff
