import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.MomentContribution

/-!
# Transferring a combinatorial coefficient bound to the two-rank moment

This module isolates the remaining binomial-coefficient estimate from the
already established harmonic bound. The hypothesis is explicit: no
unproved binomial estimate is silently assumed.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- If the two-rank sampling coefficient is bounded by `C²/K²`,
then the `C⁻²` factor in the support weight cancels, leaving a
pure cutoff-dependent bound. -/
theorem apTwoRankMomentContribution_cutoff_bound
    (C K : ℕ) (hC : 0 < C) (hK : 0 < K)
    (hcoeff :
      (((C + 1).choose 3 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 2 : ℝ))) ≤
          (C : ℝ) ^ 2 / (K : ℝ) ^ 2) :
    apTwoRankMomentContribution C K ≤
      (7 / (K : ℝ) ^ 2) *
        (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) ^ 2 := by
  let H : ℝ := ∑ a : Fin K, 1 / ((a.val : ℝ) + 1)
  have hH : 0 ≤ H := by
    dsimp [H]
    positivity
  have hfactor : 0 ≤ (7 / (C : ℝ) ^ 2) * H ^ 2 := by
    positivity
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  calc
    apTwoRankMomentContribution C K ≤
        (((C + 1).choose 3 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
          ((7 / (C : ℝ) ^ 2) * H ^ 2) := by
            simpa [H] using apTwoRankMomentContribution_harmonic_bound C K hC
    _ ≤ ((C : ℝ) ^ 2 / (K : ℝ) ^ 2) *
          ((7 / (C : ℝ) ^ 2) * H ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff hfactor
    _ = (7 / (K : ℝ) ^ 2) * H ^ 2 := by
          field_simp

end
end NRRGProportionalCutoff
