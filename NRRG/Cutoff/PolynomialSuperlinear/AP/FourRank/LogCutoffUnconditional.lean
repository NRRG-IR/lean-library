import NRRG.Cutoff.PolynomialSuperlinear.AP.FourRank.CoefficientBound

/-!
# Unconditional four-support cutoff envelope

The quartic sampling-coefficient estimate transfers to the four-support
second-moment envelope. No new axioms or sorry.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The four-support contribution has a quadratic capacity-to-cutoff bound. -/
theorem apSecondMomentEnvelopeFour_le_quadratic_cutoff
    (C K : ℕ) (hC : 1 ≤ C) (hK : 4 ≤ K) :
    apSecondMomentEnvelopeFour C K ≤
      (16 / 5 : ℝ) * (C : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
  have hcpos : (0 : ℝ) < C := by
    have h : (1 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  have hkpos : (0 : ℝ) < K := by
    have h : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hcne : (C : ℝ) ≠ 0 := ne_of_gt hcpos
  have hkne : (K : ℝ) ≠ 0 := ne_of_gt hkpos
  have hbound := apSecondMomentEnvelopeFour_le_of_coefficient_bound C K
    ((16 / 5 : ℝ) * (C : ℝ) ^ 4 / (K : ℝ) ^ 4)
    (apFourRankSamplingCoefficient_le_polynomial C K hK)
  calc
    apSecondMomentEnvelopeFour C K ≤
        ((16 / 5 : ℝ) * (C : ℝ) ^ 4 / (K : ℝ) ^ 4) *
          ((K : ℝ) / (C : ℝ)) ^ 2 := hbound
    _ = (16 / 5 : ℝ) * (C : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
      field_simp

end
end NRRGProportionalCutoff
