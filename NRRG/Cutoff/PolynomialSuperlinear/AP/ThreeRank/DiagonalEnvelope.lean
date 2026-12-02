import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalSymmetry
import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.UnrestrictedWeightIdentity
import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.DiagonalWeights

/-!
# Diagonal three-rank mass: factorized envelope

Discarding the three-rank restriction gives a factorized upper bound.
The factorization is useful because the unrestricted second factor has
already been evaluated exactly as `-K/C`.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The unrestricted first-diagonal interaction mass. -/
def apFirstDiagonalUnrestrictedMass (C K : ℕ) : ℝ :=
  (∑ r : Fin K, rankErrorWeight C (fun _ => (0 : ℝ)) (r,r)) *
    (∑ q : Fin K × Fin K, rankErrorWeight C (fun _ => (0 : ℝ)) q)

/-- Exact factorization after evaluating the unrestricted second factor. -/
theorem apFirstDiagonalUnrestrictedMass_exact (C K : ℕ) (hC : 0 < C) :
    apFirstDiagonalUnrestrictedMass C K =
      (∑ r : Fin K, rankErrorWeight C (fun _ => (0 : ℝ)) (r,r)) *
        (-((K : ℝ) / (C : ℝ))) := by
  unfold apFirstDiagonalUnrestrictedMass
  rw [apUnrestrictedWeightSum_exact C K hC]

/-- The diagonal factor is the negative reciprocal-rank sum. -/
theorem apFirstDiagonalUnrestrictedMass_reciprocal (C K : ℕ)
    (hC : 0 < C) :
    apFirstDiagonalUnrestrictedMass C K =
      (∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
        ((K : ℝ) / (C : ℝ)) := by
  rw [apFirstDiagonalUnrestrictedMass_exact C K hC]
  simp_rw [rankErrorWeight_zero_diag]
  rw [Finset.sum_neg_distrib]
  ring

end
end NRRGProportionalCutoff
