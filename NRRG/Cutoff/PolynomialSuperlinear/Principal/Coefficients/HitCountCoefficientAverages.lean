import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.HitCountPowerSums

/-!
# Uniform hit-count averages of rank-pair coefficients

This module evaluates the diagonal and ordered-distinct-pair coefficients
using the previously established first and second factorial power sums.
The coefficient is written with real factorial products; converting the
binomial ratios from the conditional-moment theorem is a separate step.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Average probability of including a specified rank. -/
theorem hitCount_average_single_coefficient (C K : ℕ) (hK : 0 < K) :
    (∑ m ∈ Finset.range (C + 1), (m : ℝ) / (K : ℝ)) /
        ((C : ℝ) + 1) = (C : ℝ) / (2 * (K : ℝ)) := by
  have hKn : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have hCn : (C : ℝ) + 1 ≠ 0 := by positivity
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hitCount_sum_first]
  field_simp [hKn, hCn]

/-- Average probability of including two specified distinct ranks. -/
theorem hitCount_average_pair_coefficient (C K : ℕ) (hK : 2 ≤ K) :
    (∑ m ∈ Finset.range (C + 1),
      ((m : ℝ) * ((m : ℝ) - 1)) /
        ((K : ℝ) * ((K : ℝ) - 1))) /
        ((C : ℝ) + 1) =
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1)) := by
  have hKn : (K : ℝ) ≠ 0 := by
    exact_mod_cast (show K ≠ 0 by omega)
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  have hCn : (C : ℝ) + 1 ≠ 0 := by positivity
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hitCount_sum_factorial_two]
  field_simp [hKn, hK1, hCn]

/-- The average diagonal-only correction coefficient. -/
theorem hitCount_average_diagonal_correction (C K : ℕ) (hK : 2 ≤ K) :
    (∑ m ∈ Finset.range (C + 1),
      ((m : ℝ) / (K : ℝ) -
        ((m : ℝ) * ((m : ℝ) - 1)) /
          ((K : ℝ) * ((K : ℝ) - 1)))) /
      ((C : ℝ) + 1) =
        (C : ℝ) / (2 * (K : ℝ)) -
          ((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1)) := by
  have hsingle := hitCount_average_single_coefficient C K (by omega)
  have hpair := hitCount_average_pair_coefficient C K hK
  simpa only [Finset.sum_sub_distrib, sub_div] using
    (congrArg₂ (fun x y : ℝ => x - y) hsingle hpair)

end
end NRRGProportionalCutoff
