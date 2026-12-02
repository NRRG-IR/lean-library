import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.HarmonicSquare

/-!
# Normalized harmonic-square bound for the two-rank AP support class

This module isolates the C⁻² scale in the finite harmonic-square bound.
No asymptotic claim is made here.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The reciprocal-rank sum with the common C factor pulled out. -/
theorem apTwoRank_reciprocal_sum_factor (C K : ℕ) (hC : 0 < C) :
    (∑ a : Fin K, 1 / ((C : ℝ) * ((a.val : ℝ) + 1))) =
      (1 / (C : ℝ)) * (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have ha0 : ((a.val : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The cardinality-two AP support mass is bounded by seven times
 the square of the ordinary finite harmonic sum, divided by C². -/
theorem apSupportClassWeight_two_normalized_harmonic (C K : ℕ)
    (hC : 0 < C) :
    apSupportClassWeight C K 2 ≤
      (7 / (C : ℝ) ^ 2) *
        (∑ a : Fin K, 1 / ((a.val : ℝ) + 1)) ^ 2 := by
  have h := apSupportClassWeight_two_harmonic_square C K hC
  rw [apTwoRank_reciprocal_sum_factor C K hC] at h
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  convert h using 1; field_simp

end
end NRRGProportionalCutoff
