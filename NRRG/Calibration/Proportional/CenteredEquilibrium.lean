import NRRG.Calibration.Proportional.MSEEquilibrium

/-! Phase IV.9B.1: exact centered objective and explained-variance transfer.
The centered proxy profile separates hit-count variance from conditional
rank variance. Global localization is left to subsequent modules. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Explained variance reverses the centered residual variance order. -/
theorem finiteCalibrationEV_le_iff {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s t : ℝ) :
    finiteCalibrationEV C K s ≤ finiteCalibrationEV C K t ↔
      finiteCalibrationResidualVariance C K t ≤
        finiteCalibrationResidualVariance C K s := by
  unfold finiteCalibrationEV
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right
    (finiteCalibrationAPVariance_pos hC hCK)]

/-- Recover centered residual variance from explained variance. -/
theorem finiteCalibrationResidualVariance_eq_of_EV {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationResidualVariance C K s =
      (1 - finiteCalibrationEV C K s) * finiteCalibrationAPVariance C K := by
  unfold finiteCalibrationEV
  rw [sub_sub_cancel, div_mul_cancel₀ _ (ne_of_gt (finiteCalibrationAPVariance_pos hC hCK))]

/-- Centered proxy risk: subtract the squared proxy mean residual. -/
def centeredProxyRisk (C K : ℕ) (s : ℝ) : ℝ :=
  proxyMSE C K s - (((C : ℝ) / K) *
    (normalizedTotal C K s * hitMoment C 1 - hitMoment C 2)) ^ 2

/-- Exact centered proxy profile, separating hit-count and rank variation. -/
theorem centeredProxyRisk_closed {C K : ℕ}
    (hC : 0 < C) (hK : 1 < K) (hCK : C ≤ K) (s : ℝ) :
    centeredProxyRisk C K s =
      ((C : ℝ) / K) ^ 2 *
        (normalizedTotal C K s ^ 2 * (hitMoment C 2 - hitMoment C 1 ^ 2) -
          2 * normalizedTotal C K s * (hitMoment C 3 - hitMoment C 1 * hitMoment C 2) +
          (hitMoment C 4 - hitMoment C 2 ^ 2)) +
      (((C : ℝ) / K) * hitMoment C 1 - ((C : ℝ) / K) ^ 2 * hitMoment C 2) *
        populationCorrection C K s := by
  unfold centeredProxyRisk
  rw [proxyMSE_closed hC hK hCK]
  ring

/-- The limiting centered profile has its unique minimum at unit total mass
and zero conditional rank variation, when the latter is nonnegative. -/
theorem centeredProxy_limit_profile_gap (b a v : ℝ) :
    b ^ 2 * (a ^ 2 / 12 - a / 6 + 4 / 45) +
      (b / 2 - b ^ 2 / 3) * v =
    b ^ 2 / 180 + b ^ 2 * (a - 1) ^ 2 / 12 +
      (b / 2 - b ^ 2 / 3) * v := by
  ring

/-- EV convergence to the canonical value is equivalent to convergence
of centered residual variance to the canonical floor. No degree limit
is assumed. -/
theorem proportional_calibration_EV_tendsto_iff_residualVariance
    {K : ℕ → ℕ} {κ : ℝ} (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (fun C => finiteCalibrationEV C (K C) (s C)) atTop (𝓝 (15 / 16)) ↔
      Tendsto (fun C => finiteCalibrationResidualVariance C (K C) (s C))
        atTop (𝓝 (1 / (180 * κ ^ 2))) := by
  have hk : 0 < κ := by linarith
  constructor
  · intro hz
    have hc : ∀ᶠ C : ℕ in atTop, 0 < C := eventually_gt_atTop 0
    obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).mul
      (proportional_calibration_APVariance_tendsto hκ hr)
    have he : (1 - (15 / 16 : ℝ)) * (4 / (45 * κ ^ 2)) =
        1 / (180 * κ ^ 2) := by
      field_simp [hk.ne']; norm_num
    rw [he] at h
    apply h.congr'
    filter_upwards [hc, hCK] with C hc' hCK'
    exact (finiteCalibrationResidualVariance_eq_of_EV hc' hCK' (s C)).symm
  · intro hv
    have hd : 4 / (45 * κ ^ 2) ≠ 0 := by positivity
    have hq := hv.div (proportional_calibration_APVariance_tendsto hκ hr) hd
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hq
    have he : 1 - (1 / (180 * κ ^ 2)) / (4 / (45 * κ ^ 2)) = (15 / 16 : ℝ) := by
      field_simp [hk.ne']; norm_num
    rw [he] at h
    exact h

end
end NRRGProportionalCutoff
