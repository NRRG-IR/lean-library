import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.HockeyStick

/-!
# Positivity of the deterministic AP support-class weights

The hockey-stick formula separates the benchmark second moment into four
terms. This module establishes that every term is nonnegative, so later
estimates may bound the classes independently.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Every deterministic support-class weight is nonnegative. -/
theorem apSupportClassWeight_nonneg (C K d : ℕ) :
    0 ≤ apSupportClassWeight C K d := by
  classical
  unfold apSupportClassWeight
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact rankErrorWeight_zero_mul_nonneg p q
  · exact le_refl 0

/-- The averaged probability coefficient is nonnegative. -/
theorem apHockeyStickCoefficient_nonneg (C K d : ℕ) :
    0 ≤ ((C + 1).choose (d + 1) : ℝ) /
      (((C : ℝ) + 1) * (K.choose d : ℝ)) := by
  apply div_nonneg
  · exact Nat.cast_nonneg _
  · exact mul_nonneg (by positivity) (Nat.cast_nonneg _)

/-- Each of the four contributions to the benchmark AP second moment
    is nonnegative. -/
theorem apHockeyStickTerm_nonneg (C K d : ℕ) :
    0 ≤ (((C + 1).choose (d + 1) : ℝ) /
        (((C : ℝ) + 1) * (K.choose d : ℝ))) *
        apSupportClassWeight C K d := by
  exact mul_nonneg
    (apHockeyStickCoefficient_nonneg C K d)
    (apSupportClassWeight_nonneg C K d)

end
end NRRGProportionalCutoff
