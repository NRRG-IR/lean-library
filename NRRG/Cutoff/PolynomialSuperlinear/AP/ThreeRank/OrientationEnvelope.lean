import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.OrientationComparison
import NRRG.Cutoff.PolynomialSuperlinear.AP.HigherSupport.Envelope
import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.UnrestrictedWeightIdentity

/-!
# Uniform finite envelopes for three-rank orientations

These are preliminary envelopes, not the sharp harmonic estimate.
They transfer the already established exact unrestricted AP weight sum
through the orientation comparison inequalities.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Each orientation is bounded by the square of the unrestricted AP weight sum. -/
theorem apThreeRank_orientation_le_weightSquare (C K : ℕ) (i : Fin 4) :
    apThreeRankOrientationMass C K i ≤
      (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 := by
  calc
    _ ≤ apThreeRankBothOffDiagonalMass C K :=
      apThreeRank_orientation_le_offdiagonal C K i
    _ ≤ apSupportClassWeight C K 3 :=
      apThreeRank_offdiagonal_le_total C K
    _ ≤ _ := apSupportClassWeight_le_weightSquare C K 3

/-- The doubled mixed orientation obeys the same unrestricted envelope. -/
theorem apThreeRank_twice_mixed_le_weightSquare (C K : ℕ) :
    2 * apThreeRankOrientationMass C K ⟨1, by decide⟩ ≤
      (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 := by
  calc
    _ ≤ apThreeRankBothOffDiagonalMass C K :=
      apThreeRank_twice_mixed_le_offdiagonal C K
    _ ≤ apSupportClassWeight C K 3 :=
      apThreeRank_offdiagonal_le_total C K
    _ ≤ _ := apSupportClassWeight_le_weightSquare C K 3

/-- Explicit finite bound for every orientation when C is positive. -/
theorem apThreeRank_orientation_le_Ksq_div_Csq
    (C K : ℕ) (hC : 0 < C) (i : Fin 4) :
    apThreeRankOrientationMass C K i ≤
      ((K : ℝ) / (C : ℝ)) ^ 2 := by
  calc
    _ ≤ (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 :=
      apThreeRank_orientation_le_weightSquare C K i
    _ = _ := by rw [apUnrestrictedWeightSum_exact C K hC]; ring

/-- The combined mixed orientations also satisfy the same explicit bound. -/
theorem apThreeRank_twice_mixed_le_Ksq_div_Csq
    (C K : ℕ) (hC : 0 < C) :
    2 * apThreeRankOrientationMass C K ⟨1, by decide⟩ ≤
      ((K : ℝ) / (C : ℝ)) ^ 2 := by
  calc
    _ ≤ (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 :=
      apThreeRank_twice_mixed_le_weightSquare C K
    _ = _ := by rw [apUnrestrictedWeightSum_exact C K hC]; ring

end
end NRRGProportionalCutoff
