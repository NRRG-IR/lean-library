import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.UnrestrictedWeightIdentity

/-!
# Explicit higher-support AP moment envelopes

The exact unrestricted rank-pair weight sum eliminates the double sum
from the support-class bounds. The three-rank estimate remains too coarse
for the desired sharp asymptotics; the four-rank estimate is useful.
-/

namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Every support-class contribution admits an explicit finite bound. -/
theorem apSupportMomentContribution_le_explicit (C K d : ℕ)
    (hC : 0 < C) :
    apSupportMomentContribution C K d ≤
      (((C + 1).choose (d + 1) : ℝ) /
        (((C : ℝ) + 1) * (K.choose d : ℝ))) *
        ((K : ℝ) / (C : ℝ)) ^ 2 := by
  calc
    apSupportMomentContribution C K d ≤
        (((C + 1).choose (d + 1) : ℝ) /
          (((C : ℝ) + 1) * (K.choose d : ℝ))) *
          (∑ p : Fin K × Fin K,
            rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 :=
      apSupportMomentContribution_le_weightSquare C K d
    _ = _ := by
      rw [apUnrestrictedWeightSum_exact C K hC]
      ring

/-- Explicit four-rank estimate without an unrestricted rank-pair sum. -/
theorem apFourRankMomentContribution_le_explicit (C K : ℕ)
    (hC : 0 < C) :
    apSupportMomentContribution C K 4 ≤
      (((C + 1).choose 5 : ℝ) /
        (((C : ℝ) + 1) * (K.choose 4 : ℝ))) *
        ((K : ℝ) / (C : ℝ)) ^ 2 := by
  exact apSupportMomentContribution_le_explicit C K 4 hC

/-- Explicit combined higher-support estimate. -/
theorem apHigherSupportMomentContribution_le_explicit (C K : ℕ)
    (hC : 0 < C) :
    apSupportMomentContribution C K 3 +
        apSupportMomentContribution C K 4 ≤
      ( (((C + 1).choose 4 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 3 : ℝ))) +
        (((C + 1).choose 5 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 4 : ℝ))) ) *
        ((K : ℝ) / (C : ℝ)) ^ 2 := by
  calc
    apSupportMomentContribution C K 3 +
        apSupportMomentContribution C K 4 ≤
      ( (((C + 1).choose 4 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 3 : ℝ))) +
        (((C + 1).choose 5 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 4 : ℝ))) ) *
        (∑ p : Fin K × Fin K,
          rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 :=
      apHigherSupportMomentContribution_le_weightSquare C K
    _ = _ := by
      rw [apUnrestrictedWeightSum_exact C K hC]
      ring

end
end NRRGProportionalCutoff
