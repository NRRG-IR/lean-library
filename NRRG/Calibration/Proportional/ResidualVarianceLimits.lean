import NRRG.Calibration.Proportional.MeanLimits

/-! Proportional residual variance and error composition for moving degrees. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

theorem proportional_calibration_bias_sq_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => (finiteCalibrationResidualBias C (K C) (s C)) ^ 2)
      atTop (𝓝 (1 / (36 * κ ^ 2))) := by
  have h := (proportional_calibration_residualBias_tendsto hκ hr s hs).pow 2
  have he : (-1 / (6 * κ)) ^ 2 = 1 / (36 * κ ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at h
  exact h

theorem proportional_calibration_residualVariance_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteCalibrationResidualVariance C (K C) (s C))
      atTop (𝓝 (1 / (180 * κ ^ 2))) := by
  obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
  have h := (proportional_finiteMSE_tendsto_floor_of_tendsto_one hκ hr s hs).sub
    (proportional_calibration_bias_sq_tendsto hκ hr s hs)
  have he : floorRisk κ - 1 / (36 * κ ^ 2) = 1 / (180 * κ ^ 2) := by
    unfold floorRisk
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hCK] with C hc
  rw [finiteMSE_eq_residual_variance_add_bias_sq hc]
  ring

theorem proportional_calibration_bias_fraction_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => (finiteCalibrationResidualBias C (K C) (s C)) ^ 2 /
      finiteMSE C (K C) (s C)) atTop (𝓝 (5 / 6)) := by
  have hk : 0 < κ := by linarith
  have hf : floorRisk κ ≠ 0 := by unfold floorRisk; positivity
  have h := (proportional_calibration_bias_sq_tendsto hκ hr s hs).div
    (proportional_finiteMSE_tendsto_floor_of_tendsto_one hκ hr s hs) hf
  have he : (1 / (36 * κ ^ 2)) / floorRisk κ = 5 / 6 := by
    unfold floorRisk
    field_simp [hk.ne']; ring
  rw [he] at h
  exact h

theorem proportional_calibration_variance_fraction_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteCalibrationResidualVariance C (K C) (s C) /
      finiteMSE C (K C) (s C)) atTop (𝓝 (1 / 6)) := by
  have hk : 0 < κ := by linarith
  have hf : floorRisk κ ≠ 0 := by unfold floorRisk; positivity
  have h := (proportional_calibration_residualVariance_tendsto hκ hr s hs).div
    (proportional_finiteMSE_tendsto_floor_of_tendsto_one hκ hr s hs) hf
  have he : (1 / (180 * κ ^ 2)) / floorRisk κ = 1 / 6 := by
    unfold floorRisk
    field_simp [hk.ne']; ring
  rw [he] at h
  exact h

end
end NRRGProportionalCutoff
