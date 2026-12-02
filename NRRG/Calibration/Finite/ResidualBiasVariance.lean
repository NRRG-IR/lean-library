import NRRG.Calibration.Finite.APNRRGCrossMomentHarmonic

/-! Exact residual bias and variance under the original finite calibration law.
The residual is AP minus NRRG; its squared error agrees with the original
finite MSE, which uses the opposite sign. -/
namespace NRRGProportionalCutoff
noncomputable section

/-- The variance of a difference, for arbitrary finite calibration scores. -/
theorem finiteCalibrationVariance_sub {C K : ℕ} (hCK : C ≤ K)
    (f g : Finset (Fin K) → ℝ) :
    finiteCalibrationVariance C K (fun R => f R - g R) =
      finiteCalibrationVariance C K f + finiteCalibrationVariance C K g -
        2 * finiteCalibrationCovariance C K f g := by
  rw [finiteCalibrationVariance_eq_second_sub_mean_sq hCK,
    finiteCalibrationVariance_eq_second_sub_mean_sq hCK f,
    finiteCalibrationVariance_eq_second_sub_mean_sq hCK g,
    finiteCalibrationCovariance_eq_cross_sub_means hCK,
    finiteCalibrationMean_sub]
  rw [show (fun R => (f R - g R)^2) =
    (fun R => (f R ^ 2 + g R ^ 2) - (f R * g R) * 2) by funext R; ring]
  rw [finiteCalibrationMean_sub, finiteCalibrationMean_add,
    finiteCalibrationMean_mul_const]
  ring

/-- Signed residual, with AP as the reference score. -/
def finiteCalibrationResidual {K : ℕ} (C : ℕ) (s : ℝ)
    (R : Finset (Fin K)) : ℝ := ap C R - nrrg C s R

/-- Mean signed residual. -/
def finiteCalibrationResidualBias (C K : ℕ) (s : ℝ) : ℝ :=
  finiteCalibrationMean C K (finiteCalibrationResidual C s)

/-- Variance of the signed residual. -/
def finiteCalibrationResidualVariance (C K : ℕ) (s : ℝ) : ℝ :=
  finiteCalibrationVariance C K (finiteCalibrationResidual C s)

theorem finiteCalibrationResidualBias_exact (C K : ℕ) (s : ℝ) :
    finiteCalibrationResidualBias C K s =
      finiteCalibrationAPMean C K - finiteCalibrationNRRGMean C K s := by
  exact finiteCalibrationMean_sub C K (ap C) (nrrg C s)

theorem finiteCalibrationResidualVariance_exact {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationResidualVariance C K s =
      finiteCalibrationAPVariance C K + finiteCalibrationNRRGVariance C K s -
        2 * finiteCalibrationAPNRRGCovariance C K s := by
  exact finiteCalibrationVariance_sub hCK (ap C) (nrrg C s)

/-- Compatibility with the original finite MSE, without changing its law. -/
theorem finiteMSE_eq_residual_second_moment (C K : ℕ) (s : ℝ) :
    finiteMSE C K s = finiteCalibrationMean C K
      (fun R => (finiteCalibrationResidual C s R)^2) := by
  have h : (fun R : Finset (Fin K) => (nrrg C s R - ap C R)^2) =
      (fun R => (finiteCalibrationResidual C s R)^2) := by
    funext R
    unfold finiteCalibrationResidual
    ring
  change finiteCalibrationMean C K (fun R => (nrrg C s R - ap C R)^2) = _
  rw [h]

/-- Exact bias–variance decomposition of the original calibration risk. -/
theorem finiteMSE_eq_residual_variance_add_bias_sq {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteMSE C K s = finiteCalibrationResidualVariance C K s +
      (finiteCalibrationResidualBias C K s)^2 := by
  unfold finiteCalibrationResidualVariance finiteCalibrationResidualBias
  rw [finiteCalibrationVariance_eq_second_sub_mean_sq hCK,
    finiteMSE_eq_residual_second_moment]
  ring

theorem finiteCalibrationResidualVariance_nonneg (C K : ℕ) (s : ℝ) :
    0 ≤ finiteCalibrationResidualVariance C K s := by
  exact finiteCalibrationVariance_nonneg C K (finiteCalibrationResidual C s)

/-- The original MSE dominates the squared signed bias. -/
theorem finiteCalibrationResidualBias_sq_le_MSE {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    (finiteCalibrationResidualBias C K s)^2 ≤ finiteMSE C K s := by
  rw [finiteMSE_eq_residual_variance_add_bias_sq hCK]
  linarith [finiteCalibrationResidualVariance_nonneg C K s]

/-- The original MSE dominates the centered residual variance. -/
theorem finiteCalibrationResidualVariance_le_MSE {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationResidualVariance C K s ≤ finiteMSE C K s := by
  rw [finiteMSE_eq_residual_variance_add_bias_sq hCK]
  linarith [sq_nonneg (finiteCalibrationResidualBias C K s)]

end
end NRRGProportionalCutoff
