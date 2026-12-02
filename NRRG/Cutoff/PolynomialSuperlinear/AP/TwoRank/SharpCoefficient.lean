import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.CoefficientExact

/-!
# Sharper two-rank AP moment bound

Retain the exact finite-population denominator K(K-1) and the
factor 1/3 in the hockey-stick coefficient. This improves the
previous 7 H_K²/K² bound without any asymptotic assumptions.
-/

namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- The exact two-rank sampling coefficient is at most
`C²/(3 K (K-1))`. -/
theorem apTwoRankMomentCoefficient_sharp (C K : ℕ)
    (hC : 0 < C) (hK : 2 ≤ K) :
    (((C + 1).choose 3 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 2 : ℝ))) ≤
        (C : ℝ) ^ 2 /
          (3 * (K : ℝ) * ((K : ℝ) - 1)) := by
  rw [apTwoRankMomentCoefficient_closed C K hC hK]
  have hCr : (0 : ℝ) ≤ C := by positivity
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hden : (0 : ℝ) < 3 * (K : ℝ) * ((K : ℝ) - 1) := by
    apply mul_pos
    · positivity
    · linarith
  have hnum : (C : ℝ) * ((C : ℝ) - 1) ≤ (C : ℝ) ^ 2 := by
    nlinarith
  have hdeneq : 3 * ((K : ℝ) * ((K : ℝ) - 1)) =
      3 * (K : ℝ) * ((K : ℝ) - 1) := by ring
  rw [hdeneq]
  exact (div_le_div_iff_of_pos_right hden).2 hnum

/-- The sharpened finite two-rank AP moment estimate. -/
theorem apTwoRankMomentContribution_sharp
    (C K : ℕ) (hC : 0 < C) (hK : 2 ≤ K) :
    apTwoRankMomentContribution C K ≤
      (7 / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) ^ 2 := by
  let H : ℝ := ∑ a : Fin K, 1 / ((a.val : ℝ) + 1)
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hden : (0 : ℝ) < 3 * (K : ℝ) * ((K : ℝ) - 1) := by
    apply mul_pos
    · positivity
    · linarith
  have hC0 : (C : ℝ) ≠ 0 := ne_of_gt hCpos
  have hfactor : 0 ≤ (7 / (C : ℝ) ^ 2) * H ^ 2 := by
    positivity
  calc
    apTwoRankMomentContribution C K ≤
        (((C + 1).choose 3 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 2 : ℝ))) *
          ((7 / (C : ℝ) ^ 2) * H ^ 2) := by
            simpa [H] using apTwoRankMomentContribution_harmonic_bound C K hC
    _ ≤ ((C : ℝ) ^ 2 /
          (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          ((7 / (C : ℝ) ^ 2) * H ^ 2) :=
            mul_le_mul_of_nonneg_right
              (apTwoRankMomentCoefficient_sharp C K hC hK) hfactor
    _ = (7 / (3 * (K : ℝ) * ((K : ℝ) - 1))) * H ^ 2 := by
          field_simp

end
end NRRGProportionalCutoff
