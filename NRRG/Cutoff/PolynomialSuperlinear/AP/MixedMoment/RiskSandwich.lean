import NRRG.Cutoff.PolynomialSuperlinear.AP.MixedMoment.ParameterizedYoung

/-!
# Parameterized two-sided control of the conditional squared-error risk

Young's inequality gives a finite risk sandwich without assuming that the
NRRG–AP mixed moment is asymptotically negligible.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A lower bound on the conditional mixed moment, for any positive parameter. -/
theorem conditional_nrrg_ap_parameterized_cross_ge
    (C K m : ℕ) (s ε : ℝ) (hε : 0 < ε) :
    -(ε * maskMean K m (fun R => (nrrg C s R) ^ 2) +
        maskMean K m (fun R => (ap C R) ^ 2) / ε) ≤
      2 * maskMean K m (fun R => nrrg C s R * ap C R) := by
  unfold maskMean
  have hsum :
      (∑ R ∈ masks K m,
          -(ε * (nrrg C s R) ^ 2 + (ap C R) ^ 2 / ε)) ≤
        ∑ R ∈ masks K m, 2 * (nrrg C s R * ap C R) := by
    apply Finset.sum_le_sum
    intro R hR
    exact nrrg_ap_parameterized_young_lower _ _ ε hε
  have hdiv := div_le_div_of_nonneg_right hsum
    (Nat.cast_nonneg (K.choose m) : (0 : ℝ) ≤ _)
  simpa only [Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv,
    mul_add, neg_add_rev, neg_mul, mul_neg,
    mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- A finite two-sided parameterized risk estimate. -/
theorem conditional_squared_error_parameterized_sandwich
    (C K m : ℕ) (s ε : ℝ) (hε : 0 < ε) :
    (1 - ε) * maskMean K m (fun R => (nrrg C s R) ^ 2) +
        (1 - 1 / ε) * maskMean K m (fun R => (ap C R) ^ 2) ≤
      maskMean K m (fun R => (nrrg C s R - ap C R) ^ 2) ∧
    maskMean K m (fun R => (nrrg C s R - ap C R) ^ 2) ≤
      (1 + ε) * maskMean K m (fun R => (nrrg C s R) ^ 2) +
        (1 + 1 / ε) * maskMean K m (fun R => (ap C R) ^ 2) := by
  have hu := conditional_nrrg_ap_parameterized_cross_le C K m s ε hε
  have hl := conditional_nrrg_ap_parameterized_cross_ge C K m s ε hε
  rw [conditional_squared_error_decomposition]
  constructor
  · calc
      (1 - ε) * maskMean K m (fun R => (nrrg C s R) ^ 2) +
          (1 - 1 / ε) * maskMean K m (fun R => (ap C R) ^ 2)
          = maskMean K m (fun R => (nrrg C s R) ^ 2) -
              (ε * maskMean K m (fun R => (nrrg C s R) ^ 2) +
                maskMean K m (fun R => (ap C R) ^ 2) / ε) +
              maskMean K m (fun R => (ap C R) ^ 2) := by ring
      _ ≤ maskMean K m (fun R => (nrrg C s R) ^ 2) -
            2 * maskMean K m (fun R => nrrg C s R * ap C R) +
            maskMean K m (fun R => (ap C R) ^ 2) := by linarith only [hu]
  · calc
      maskMean K m (fun R => (nrrg C s R) ^ 2) -
          2 * maskMean K m (fun R => nrrg C s R * ap C R) +
          maskMean K m (fun R => (ap C R) ^ 2)
          ≤ maskMean K m (fun R => (nrrg C s R) ^ 2) +
              (ε * maskMean K m (fun R => (nrrg C s R) ^ 2) +
                maskMean K m (fun R => (ap C R) ^ 2) / ε) +
              maskMean K m (fun R => (ap C R) ^ 2) := by linarith only [hl]
      _ = (1 + ε) * maskMean K m (fun R => (nrrg C s R) ^ 2) +
            (1 + 1 / ε) * maskMean K m (fun R => (ap C R) ^ 2) := by ring

end
end NRRGProportionalCutoff
