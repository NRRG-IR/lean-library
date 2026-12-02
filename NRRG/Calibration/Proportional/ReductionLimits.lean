import NRRG.Calibration.Proportional.APVarianceLimits

/-! Universal proportional reduction limits for moving degrees and asymptotically
MSE-optimal sequences under the original finite calibration law. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Universal proportional limit of ZeroReduction, including moving degrees. -/
theorem proportional_calibration_ZeroReduction_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteCalibrationZeroReduction C (K C) (s C))
      atTop (𝓝 (5 / 6)) := by
  have hk : 0 < κ := by linarith
  have hd : (1 / (5 * κ ^ 2)) ≠ 0 := by positivity
  have hq := (proportional_finiteMSE_tendsto_floor_of_tendsto_one hκ hr s hs).div
    (proportional_calibration_APSecondMoment_tendsto hκ hr) hd
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
  have he : 1 - (floorRisk κ) / (1 / (5 * κ ^ 2)) = 5 / 6 := by
    unfold floorRisk
    field_simp [hk.ne']; norm_num
  rw [he] at h
  exact h

/-- Universal proportional limit of R2, including moving degrees. -/
theorem proportional_calibration_R2_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteCalibrationR2 C (K C) (s C))
      atTop (𝓝 (5 / 8)) := by
  have hk : 0 < κ := by linarith
  have hd : (4 / (45 * κ ^ 2)) ≠ 0 := by positivity
  have hq := (proportional_finiteMSE_tendsto_floor_of_tendsto_one hκ hr s hs).div
    (proportional_calibration_APVariance_tendsto hκ hr) hd
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
  have he : 1 - (floorRisk κ) / (4 / (45 * κ ^ 2)) = 5 / 8 := by
    unfold floorRisk
    field_simp [hk.ne']; norm_num
  rw [he] at h
  exact h

/-- Universal proportional limit of EV, including moving degrees. -/
theorem proportional_calibration_EV_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteCalibrationEV C (K C) (s C))
      atTop (𝓝 (15 / 16)) := by
  have hk : 0 < κ := by linarith
  have hd : (4 / (45 * κ ^ 2)) ≠ 0 := by positivity
  have hq := (proportional_calibration_residualVariance_tendsto hκ hr s hs).div
    (proportional_calibration_APVariance_tendsto hκ hr) hd
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
  have he : 1 - (1 / (180 * κ ^ 2)) / (4 / (45 * κ ^ 2)) = 15 / 16 := by
    field_simp [hk.ne']; norm_num
  rw [he] at h
  exact h

/-- The three universal limits hold simultaneously for every asymptotically
MSE-minimizing sequence, without requiring a fixed degree. -/
theorem proportional_calibration_reductions_of_excess_risk_zero {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ)
    (hopt : Tendsto (proportionalExcessRisk K s) atTop (𝓝 0)) :
    Tendsto (fun C => finiteCalibrationZeroReduction C (K C) (s C))
        atTop (𝓝 (5 / 6)) ∧
      Tendsto (fun C => finiteCalibrationR2 C (K C) (s C))
        atTop (𝓝 (5 / 8)) ∧
      Tendsto (fun C => finiteCalibrationEV C (K C) (s C))
        atTop (𝓝 (15 / 16)) := by
  have hs := (proportional_excess_risk_zero_iff_tendsto_one hκ hr s).mp hopt
  exact ⟨proportional_calibration_ZeroReduction_tendsto hκ hr s hs,
    proportional_calibration_R2_tendsto hκ hr s hs,
    proportional_calibration_EV_tendsto hκ hr s hs⟩

end
end NRRGProportionalCutoff
