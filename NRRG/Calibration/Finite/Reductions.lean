import NRRG.Calibration.Finite.ResidualBiasVariance

/-! Three approximation reduction measures for the original finite AP–NRRG
calibration law. No affine adjustment of NRRG is performed. -/
namespace NRRGProportionalCutoff
noncomputable section

/-- Relative squared-error reduction against the zero predictor. -/
def finiteCalibrationZeroReduction (C K : ℕ) (s : ℝ) : ℝ :=
  1 - finiteMSE C K s / benchmarkAPSecondMoment C K

/-- Coefficient of determination against the constant AP mean predictor. -/
def finiteCalibrationR2 (C K : ℕ) (s : ℝ) : ℝ :=
  1 - finiteMSE C K s / finiteCalibrationAPVariance C K

/-- Explained variance, using the centered residual. -/
def finiteCalibrationEV (C K : ℕ) (s : ℝ) : ℝ :=
  1 - finiteCalibrationResidualVariance C K s / finiteCalibrationAPVariance C K

/-- The AP second moment dominates its variance. -/
theorem finiteCalibrationAPVariance_le_secondMoment {C K : ℕ}
    (hCK : C ≤ K) :
    finiteCalibrationAPVariance C K ≤ benchmarkAPSecondMoment C K := by
  rw [finiteCalibrationAPVariance_exact hCK]
  linarith [sq_nonneg (finiteCalibrationAPMean C K)]

/-- The zero-predictor risk is strictly positive on the positive feasible domain. -/
theorem finiteCalibrationAPSecondMoment_pos {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) : 0 < benchmarkAPSecondMoment C K :=
  lt_of_lt_of_le (finiteCalibrationAPVariance_pos hC hCK)
    (finiteCalibrationAPVariance_le_secondMoment hCK)

/-- Expansion of the original MSE in terms of the three raw second moments. -/
theorem finiteMSE_eq_raw_moments (C K : ℕ) (s : ℝ) :
    finiteMSE C K s = benchmarkAPSecondMoment C K +
      benchmarkNRRGSecondMoment C K s - 2 * finiteCalibrationAPNRRGCrossMoment C K s := by
  rw [finiteMSE_eq_residual_second_moment]
  rw [show (fun R : Finset (Fin K) => (finiteCalibrationResidual C s R)^2) =
    (fun R => ((ap C R)^2 + (nrrg C s R)^2) - (ap C R * nrrg C s R) * 2) by
      funext R
      unfold finiteCalibrationResidual
      ring]
  rw [finiteCalibrationMean_sub, finiteCalibrationMean_add,
    finiteCalibrationMean_mul_const, finiteCalibrationMean_ap_square,
    finiteCalibrationMean_nrrg_square]
  unfold finiteCalibrationAPNRRGCrossMoment
  ring

/-- Exact raw-moment representation of the zero-baseline reduction. -/
theorem finiteCalibrationZeroReduction_exact {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationZeroReduction C K s =
      (2 * finiteCalibrationAPNRRGCrossMoment C K s - benchmarkNRRGSecondMoment C K s) /
        benchmarkAPSecondMoment C K := by
  have h := ne_of_gt (finiteCalibrationAPSecondMoment_pos hC hCK)
  unfold finiteCalibrationZeroReduction
  rw [finiteMSE_eq_raw_moments]
  field_simp [h]; ring

/-- Exact moment representation of the coefficient of determination. -/
theorem finiteCalibrationR2_exact {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationR2 C K s =
      (2 * finiteCalibrationAPNRRGCrossMoment C K s - benchmarkNRRGSecondMoment C K s -
        (finiteCalibrationAPMean C K)^2) / finiteCalibrationAPVariance C K := by
  have h := ne_of_gt (finiteCalibrationAPVariance_pos hC hCK)
  unfold finiteCalibrationR2
  rw [finiteMSE_eq_raw_moments]
  field_simp [h]
  rw [finiteCalibrationAPVariance_exact hCK]
  ring

/-- Exact covariance representation of explained variance. -/
theorem finiteCalibrationEV_exact {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationEV C K s =
      (2 * finiteCalibrationAPNRRGCovariance C K s - finiteCalibrationNRRGVariance C K s) /
        finiteCalibrationAPVariance C K := by
  have h := ne_of_gt (finiteCalibrationAPVariance_pos hC hCK)
  unfold finiteCalibrationEV
  rw [finiteCalibrationResidualVariance_exact hCK]
  field_simp [h]; ring

/-- Explained variance exceeds R² by the normalized squared signed bias. -/
theorem finiteCalibrationEV_sub_R2 {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationEV C K s - finiteCalibrationR2 C K s =
      (finiteCalibrationResidualBias C K s)^2 / finiteCalibrationAPVariance C K := by
  unfold finiteCalibrationEV finiteCalibrationR2
  rw [finiteMSE_eq_residual_variance_add_bias_sq hCK, add_div]
  ring

end
end NRRGProportionalCutoff
