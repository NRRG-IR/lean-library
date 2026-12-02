import NRRG.Calibration.Proportional.ReductionLimits

/-! Exact finite order equivalence and proportional asymptotic equilibrium
characterizations for the two MSE-based calibration reductions. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Zero-baseline reduction reverses the MSE order on the feasible domain. -/
theorem finiteCalibrationZeroReduction_le_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s t : ℝ) :
    finiteCalibrationZeroReduction C K s ≤ finiteCalibrationZeroReduction C K t ↔
      finiteMSE C K t ≤ finiteMSE C K s := by
  unfold finiteCalibrationZeroReduction
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right
    (finiteCalibrationAPSecondMoment_pos hC hCK)]

/-- R² reverses the MSE order on the feasible domain. -/
theorem finiteCalibrationR2_le_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s t : ℝ) :
    finiteCalibrationR2 C K s ≤ finiteCalibrationR2 C K t ↔
      finiteMSE C K t ≤ finiteMSE C K s := by
  unfold finiteCalibrationR2
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right
    (finiteCalibrationAPVariance_pos hC hCK)]

/-- Recover the original MSE from its zero-baseline reduction. -/
theorem finiteMSE_eq_of_ZeroReduction {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteMSE C K s =
      (1 - finiteCalibrationZeroReduction C K s) * benchmarkAPSecondMoment C K := by
  unfold finiteCalibrationZeroReduction
  rw [sub_sub_cancel, div_mul_cancel₀ _ (ne_of_gt (finiteCalibrationAPSecondMoment_pos hC hCK))]

/-- Recover the original MSE from its coefficient of determination. -/
theorem finiteMSE_eq_of_R2 {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteMSE C K s =
      (1 - finiteCalibrationR2 C K s) * finiteCalibrationAPVariance C K := by
  unfold finiteCalibrationR2
  rw [sub_sub_cancel, div_mul_cancel₀ _ (ne_of_gt (finiteCalibrationAPVariance_pos hC hCK))]

/-- The optimal zero-reduction limit characterizes convergence to degree one. -/
theorem proportional_calibration_ZeroReduction_tendsto_iff {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (fun C => finiteCalibrationZeroReduction C (K C) (s C))
      atTop (𝓝 (5 / 6)) ↔ Tendsto s atTop (𝓝 1) := by
  constructor
  · intro hz
    have hc : ∀ᶠ C : ℕ in atTop, 0 < C := eventually_gt_atTop 0
    obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).mul
      (proportional_calibration_APSecondMoment_tendsto hκ hr)
    have he : (1 - (5 / 6 : ℝ)) * (1 / (5 * κ ^ 2)) = floorRisk κ := by
      unfold floorRisk
      have hk : 0 < κ := by linarith
      field_simp [hk.ne']; norm_num
    rw [he] at h
    have hm : Tendsto (fun C => finiteMSE C (K C) (s C)) atTop (𝓝 (floorRisk κ)) := by
      apply h.congr'
      filter_upwards [hc, hCK] with C hc' hCK'
      exact (finiteMSE_eq_of_ZeroReduction hc' hCK' (s C)).symm
    exact (proportional_excess_risk_zero_iff_tendsto_one hκ hr s).mp
      ((proportional_excess_risk_zero_iff hκ hr s).mpr hm)
  · exact proportional_calibration_ZeroReduction_tendsto hκ hr s

/-- The optimal R² limit characterizes convergence to degree one. -/
theorem proportional_calibration_R2_tendsto_iff {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (fun C => finiteCalibrationR2 C (K C) (s C))
      atTop (𝓝 (5 / 8)) ↔ Tendsto s atTop (𝓝 1) := by
  constructor
  · intro hz
    have hc : ∀ᶠ C : ℕ in atTop, 0 < C := eventually_gt_atTop 0
    obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).mul
      (proportional_calibration_APVariance_tendsto hκ hr)
    have he : (1 - (5 / 8 : ℝ)) * (4 / (45 * κ ^ 2)) = floorRisk κ := by
      unfold floorRisk
      have hk : 0 < κ := by linarith
      field_simp [hk.ne']; norm_num
    rw [he] at h
    have hm : Tendsto (fun C => finiteMSE C (K C) (s C)) atTop (𝓝 (floorRisk κ)) := by
      apply h.congr'
      filter_upwards [hc, hCK] with C hc' hCK'
      exact (finiteMSE_eq_of_R2 hc' hCK' (s C)).symm
    exact (proportional_excess_risk_zero_iff_tendsto_one hκ hr s).mp
      ((proportional_excess_risk_zero_iff hκ hr s).mpr hm)
  · exact proportional_calibration_R2_tendsto hκ hr s

end
end NRRGProportionalCutoff
