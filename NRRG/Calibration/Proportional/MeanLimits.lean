import NRRG.Calibration.Finite.ReductionOrdering
import NRRG.Cutoff.Proportional.AsymptoticOptimality

/-! Proportional limits of the AP and NRRG means and signed residual bias.
The NRRG degree may move with capacity, provided it tends to one. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

theorem calibration_harmonic_one_div_tendsto_zero :
    Tendsto (fun n : ℕ => harmonic n 1 / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh := (Real.tendsto_harmonic_sub_log.div_atTop hn).add hlog
  simp only [zero_add] at hh
  apply hh.congr
  intro n
  rw [← add_div, sub_add_cancel, ← rank_reciprocal_sum]
  simp only [one_div, ← Real.rpow_neg_one]
  rw [harmonic_eq_powerSum, powerSum_eq_rank_sum]
  rfl

theorem proportional_calibration_APMean_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => finiteCalibrationAPMean C (K C)) atTop (𝓝 (1 / (3 * κ))) := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have hk : κ ≠ 0 := by linarith
  have hb := reciprocal_cutoff_ratio hk hr
  have hh := calibration_harmonic_one_div_tendsto_zero.comp hK
  have hi : Tendsto (fun C : ℕ => 1 / (K C : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hK
  have h := (hh.div_const 2).add (((hb.sub hi).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hh)).div
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hi).const_mul 3) (by norm_num))
  have he : (0 : ℝ) / 2 + ((1 / κ - 0) * (1 - 0)) / (3 * (1 - 0)) = 1 / (3 * κ) := by
      field_simp [show κ ≠ 0 by linarith]; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hCK, eventually_ge_atTop (2 : ℕ)] with C hc hC
  have hK2 : 2 ≤ K C := le_trans hC hc
  have hk0 : (K C : ℝ) ≠ 0 := by exact_mod_cast (show K C ≠ 0 by omega)
  have hk1 : (K C : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ K C := by exact_mod_cast hK2
    linarith
  rw [finiteCalibrationAPMean_harmonic (by omega : 0 < C) hc hK2]
  change harmonic (K C) 1 / (K C : ℝ) / 2 +
    (((C : ℝ) / (K C : ℝ) - 1 / (K C : ℝ)) *
      (1 - harmonic (K C) 1 / (K C : ℝ))) /
      (3 * (1 - 1 / (K C : ℝ))) = _
  field_simp [hk0, hk1]

theorem proportional_calibration_NRRGMean_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteCalibrationNRRGMean C (K C) (s C)) atTop (𝓝 (1 / (2 * κ))) := by
  obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
  have hb := reciprocal_cutoff_ratio (show κ ≠ 0 by linarith) hr
  have ha := proportional_moving_normalizedTotal_tendsto hκ hr s hs
  have h := (hb.div_const 2).mul ha
  have he : (1 / κ / 2) * 1 = 1 / (2 * κ) := by field_simp [show κ ≠ 0 by linarith]
  rw [he] at h
  apply h.congr'
  filter_upwards [hCK, eventually_ge_atTop (1 : ℕ)] with C hc hC
  rw [finiteCalibrationNRRGMean_harmonic (by omega : 0 < K C) hc,
    normalizedTotal_eq hc, ← harmonic_eq_powerSum, ← harmonic_eq_powerSum]
  ring

theorem proportional_calibration_residualBias_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteCalibrationResidualBias C (K C) (s C)) atTop
      (𝓝 (-1 / (6 * κ))) := by
  have h := (proportional_calibration_APMean_tendsto hκ hr).sub
    (proportional_calibration_NRRGMean_tendsto hκ hr s hs)
  have he : 1 / (3 * κ) - 1 / (2 * κ) = -1 / (6 * κ) := by field_simp [show κ ≠ 0 by linarith]; ring
  rw [he] at h
  exact h.congr (fun C => (finiteCalibrationResidualBias_exact C (K C) (s C)).symm)

end
end NRRGProportionalCutoff
