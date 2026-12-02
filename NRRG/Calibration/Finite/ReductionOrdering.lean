import NRRG.Calibration.Finite.Reductions

/-! Positivity, ordering and equality criteria for the three finite reductions. -/
namespace NRRGProportionalCutoff
noncomputable section

theorem finiteCalibrationZeroReduction_pos_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    0 < finiteCalibrationZeroReduction C K s ↔
      benchmarkNRRGSecondMoment C K s < 2 * finiteCalibrationAPNRRGCrossMoment C K s := by
  rw [finiteCalibrationZeroReduction_exact hC hCK]
  exact (div_pos_iff_of_pos_right (finiteCalibrationAPSecondMoment_pos hC hCK)).trans sub_pos

theorem finiteCalibrationR2_pos_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    0 < finiteCalibrationR2 C K s ↔ finiteMSE C K s < finiteCalibrationAPVariance C K := by
  unfold finiteCalibrationR2
  rw [sub_pos, div_lt_iff₀ (finiteCalibrationAPVariance_pos hC hCK), one_mul]

theorem finiteCalibrationEV_pos_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    0 < finiteCalibrationEV C K s ↔
      finiteCalibrationNRRGVariance C K s < 2 * finiteCalibrationAPNRRGCovariance C K s := by
  rw [finiteCalibrationEV_exact hC hCK]
  exact (div_pos_iff_of_pos_right (finiteCalibrationAPVariance_pos hC hCK)).trans sub_pos

theorem finiteCalibrationR2_le_ZeroReduction {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationR2 C K s ≤ finiteCalibrationZeroReduction C K s := by
  have hm : 0 ≤ finiteMSE C K s := le_trans (sq_nonneg _) (finiteCalibrationResidualBias_sq_le_MSE
      hCK s)
  have hv := finiteCalibrationAPVariance_pos hC hCK
  have hs := finiteCalibrationAPSecondMoment_pos hC hCK
  have hd := finiteCalibrationAPVariance_le_secondMoment hCK
  unfold finiteCalibrationR2 finiteCalibrationZeroReduction
  have h : finiteMSE C K s / benchmarkAPSecondMoment C K ≤
      finiteMSE C K s / finiteCalibrationAPVariance C K := by
    apply (div_le_div_iff₀ hs hv).2
    exact mul_le_mul_of_nonneg_left hd hm
  linarith

theorem finiteCalibrationR2_le_EV {C K : ℕ} (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationR2 C K s ≤ finiteCalibrationEV C K s := by
  have h := finiteCalibrationEV_sub_R2 hCK s
  have hv : 0 ≤ finiteCalibrationAPVariance C K := by
    exact finiteCalibrationVariance_nonneg C K (ap C)
  have hn := div_nonneg (sq_nonneg (finiteCalibrationResidualBias C K s)) hv
  linarith

theorem finiteCalibrationZeroReduction_le_one {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) : finiteCalibrationZeroReduction C K s ≤ 1 := by
  have hm : 0 ≤ finiteMSE C K s := le_trans (sq_nonneg _) (finiteCalibrationResidualBias_sq_le_MSE
      hCK s)
  unfold finiteCalibrationZeroReduction
  linarith [div_nonneg hm (le_of_lt (finiteCalibrationAPSecondMoment_pos hC hCK))]

theorem finiteCalibrationEV_le_one {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) : finiteCalibrationEV C K s ≤ 1 := by
  unfold finiteCalibrationEV
  linarith [div_nonneg (finiteCalibrationResidualVariance_nonneg C K s)
    (le_of_lt (finiteCalibrationAPVariance_pos hC hCK))]

theorem finiteCalibrationR2_le_one {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) : finiteCalibrationR2 C K s ≤ 1 :=
  le_trans (finiteCalibrationR2_le_EV hCK s) (finiteCalibrationEV_le_one hC hCK s)

theorem finiteCalibrationEV_eq_R2_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationEV C K s = finiteCalibrationR2 C K s ↔
      finiteCalibrationResidualBias C K s = 0 := by
  have hv := ne_of_gt (finiteCalibrationAPVariance_pos hC hCK)
  rw [← sub_eq_zero, finiteCalibrationEV_sub_R2 hCK]
  simp [div_eq_zero_iff, hv]

theorem finiteCalibrationZeroReduction_eq_one_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationZeroReduction C K s = 1 ↔ finiteMSE C K s = 0 := by
  unfold finiteCalibrationZeroReduction
  have hv := ne_of_gt (finiteCalibrationAPSecondMoment_pos hC hCK)
  constructor
  · intro h
    have hz : finiteMSE C K s / benchmarkAPSecondMoment C K = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right hv
  · intro h
    simp [h]

theorem finiteCalibrationR2_eq_one_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationR2 C K s = 1 ↔ finiteMSE C K s = 0 := by
  unfold finiteCalibrationR2
  have hv := ne_of_gt (finiteCalibrationAPVariance_pos hC hCK)
  constructor
  · intro h
    have hz : finiteMSE C K s / finiteCalibrationAPVariance C K = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right hv
  · intro h
    simp [h]

theorem finiteCalibrationEV_eq_one_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationEV C K s = 1 ↔ finiteCalibrationResidualVariance C K s = 0 := by
  unfold finiteCalibrationEV
  have hv := ne_of_gt (finiteCalibrationAPVariance_pos hC hCK)
  constructor
  · intro h
    have hz : finiteCalibrationResidualVariance C K s / finiteCalibrationAPVariance C K = 0 := by
        linarith
    exact (div_eq_zero_iff.mp hz).resolve_right hv
  · intro h
    simp [h]

end
end NRRGProportionalCutoff
