import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.OffDiagonalPolynomialSplit

/-!
# Positive diagonal and off-diagonal coefficients

For a feasible cutoff `2 ≤ K` and `C ≤ K`, the averaged pair coefficients
are nonnegative. The diagonal coefficient is in fact bounded below by
`C / (6*K)`. These inequalities are useful for later asymptotic comparisons.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The off-diagonal pair coefficient is nonnegative. -/
theorem principal_offDiagonal_coefficient_nonneg (C K : ℕ) (hK : 2 ≤ K) :
    0 ≤ ((C : ℝ) * ((C : ℝ) - 1)) /
      (3 * (K : ℝ) * ((K : ℝ) - 1)) := by
  have hC : 0 ≤ (C : ℝ) * ((C : ℝ) - 1) := by
    rcases C with _ | C
    · norm_num
    · have h : (1 : ℝ) ≤ (↑(C + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le C)
      positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  exact div_nonneg hC (le_of_lt (mul_pos (mul_pos (by norm_num) hKpos) hKm1))

/-- Feasibility forces the diagonal coefficient to be at least `C/(6*K)`. -/
theorem principal_diagonal_coefficient_lower_bound (C K : ℕ)
    (hK : 2 ≤ K) (hCK : C ≤ K) :
    (C : ℝ) / (6 * (K : ℝ)) ≤
      (C : ℝ) / (2 * (K : ℝ)) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
    linarith
  have hCnonneg : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hCKreal : (C : ℝ) ≤ (K : ℝ) := by exact_mod_cast hCK
  have hden : (0 : ℝ) < 3 * (K : ℝ) * ((K : ℝ) - 1) := by positivity
  have hden2 : (0 : ℝ) < 6 * (K : ℝ) := by positivity
  have hden3 : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have hbound :
      ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1)) ≤
        (C : ℝ) / (3 * (K : ℝ)) := by
    apply (div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 3 * (K : ℝ))).2
    have hproduct : (C : ℝ) * ((C : ℝ) - 1) ≤
        (C : ℝ) * ((K : ℝ) - 1) := by
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hCKreal 1) hCnonneg
    have hscaled := mul_le_mul_of_nonneg_left hproduct
      (le_of_lt (show (0 : ℝ) < 3 * (K : ℝ) by positivity))
    nlinarith
  have hidentity : (C : ℝ) / (6 * (K : ℝ)) +
      (C : ℝ) / (3 * (K : ℝ)) = (C : ℝ) / (2 * (K : ℝ)) := by
    ring
  linarith

end
end NRRGProportionalCutoff
