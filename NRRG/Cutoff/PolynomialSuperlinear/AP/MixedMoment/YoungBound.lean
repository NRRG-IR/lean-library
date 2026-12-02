import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.Perturbations
import NRRG.Cutoff.PolynomialSuperlinear.Core.RiskDecomposition

/-!
# Mixed NRRG–AP moment: unconditional finite Young bounds

The mixed moment cannot be declared negligible solely from AP second-moment
negligibility. This module gives the finite inequalities that permit such a
conclusion once the corresponding NRRG second moment is controlled.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Young's inequality, in the precise form needed for a cross moment. -/
theorem nrrg_ap_twice_product_bounds (x y : ℝ) :
    -(x ^ 2 + y ^ 2) ≤ 2 * (x * y) ∧
      2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (x + y)]
  · nlinarith [sq_nonneg (x - y)]

/-- The mixed conditional moment is bounded above by the two second moments.
This holds without assumptions on the capacity, cutoff, or exponent. -/
theorem conditional_nrrg_ap_twice_cross_le_squares
    (C K m : ℕ) (s : ℝ) :
    2 * maskMean K m (fun R => nrrg C s R * ap C R) ≤
      maskMean K m (fun R => (nrrg C s R) ^ 2) +
        maskMean K m (fun R => (ap C R) ^ 2) := by
  unfold maskMean
  have hsum :
      (∑ R ∈ masks K m, 2 * (nrrg C s R * ap C R)) ≤
        ∑ R ∈ masks K m, ((nrrg C s R) ^ 2 + (ap C R) ^ 2) := by
    apply Finset.sum_le_sum
    intro R hR
    exact (nrrg_ap_twice_product_bounds (nrrg C s R) (ap C R)).2
  have hdiv := div_le_div_of_nonneg_right hsum
    (Nat.cast_nonneg (K.choose m) : (0 : ℝ) ≤ _)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hdiv
  convert hdiv using 1 <;> ring

end
end NRRGProportionalCutoff
