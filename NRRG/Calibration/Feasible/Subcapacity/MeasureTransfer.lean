import NRRG.Calibration.Feasible.Subcapacity.Measures
import NRRG.Calibration.Feasible.Risk.MSETransfer

/-! Collection I — IV.10B.2A: transfer from finite residual moments.
The first-moment and AP-variance limits are explicit hypotheses. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

def feasibleFullResidualBias (C K : ℕ) (s : ℝ) : ℝ :=
  feasibleCalibrationMean C K (fun R => fullCapacityNRRG C s R - ap C R)

def feasibleFullResidualVariance (C K : ℕ) (s : ℝ) : ℝ :=
  feasibleFullMSE C K s - feasibleFullResidualBias C K s ^ 2

def feasibleFullAPVariance (C K : ℕ) : ℝ :=
  feasibleCalibrationMean C K (fun R => ap C R ^ 2) -
    feasibleCalibrationMean C K (ap C) ^ 2

def feasibleFullV0 (C K : ℕ) (s : ℝ) : ℝ :=
  1 - feasibleFullResidualVariance C K s / feasibleFullResidualVariance C K 0

def feasibleFullR2 (C K : ℕ) (s : ℝ) : ℝ :=
  1 - feasibleFullMSE C K s / feasibleFullAPVariance C K

def feasibleFullEV (C K : ℕ) (s : ℝ) : ℝ :=
  1 - feasibleFullResidualVariance C K s / feasibleFullAPVariance C K

theorem feasibleFullResidualVariance_subcapacity_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hb : Tendsto (fun C => feasibleFullResidualBias C (K C) s) atTop
      (𝓝 (feasibleSubcapacityBias κ s))) :
    Tendsto (fun C => feasibleFullResidualVariance C (K C) s) atTop
      (𝓝 (feasibleSubcapacityCenteredRisk κ s)) := by
  exact (feasibleFullMSE_fixed_limit (s := s) hκ hκ1 hr).sub (hb.pow 2)

theorem feasibleFullResidualVariance_zero_eventually_pos {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ)
    (hv : Tendsto (fun C => feasibleFullResidualVariance C (K C) 0) atTop
      (𝓝 (feasibleSubcapacityCenteredRisk κ 0))) :
    ∀ᶠ C in atTop, 0 < feasibleFullResidualVariance C (K C) 0 := by
  have hp : 0 < feasibleSubcapacityCenteredRisk κ 0 := by
    rw [feasibleSubcapacityCenteredRisk_zero]
    positivity
  exact hv.eventually (lt_mem_nhds hp)

theorem feasibleFullAPVariance_eventually_pos {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ)
    (hp : Tendsto (fun C => feasibleFullAPVariance C (K C)) atTop
      (𝓝 (feasibleSubcapacityAPVariance κ))) :
    ∀ᶠ C in atTop, 0 < feasibleFullAPVariance C (K C) := by
  exact hp.eventually (lt_mem_nhds (feasibleSubcapacityAPVariance_pos hκ))

theorem feasibleFullV0_subcapacity_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ)
    (hv : Tendsto (fun C => feasibleFullResidualVariance C (K C) s) atTop
      (𝓝 (feasibleSubcapacityCenteredRisk κ s)))
    (h0 : Tendsto (fun C => feasibleFullResidualVariance C (K C) 0) atTop
      (𝓝 (feasibleSubcapacityCenteredRisk κ 0))) :
    Tendsto (fun C => feasibleFullV0 C (K C) s) atTop
      (𝓝 (feasibleSubcapacityV0 κ s)) := by
  have hn : feasibleSubcapacityCenteredRisk κ 0 ≠ 0 := by
    rw [feasibleSubcapacityCenteredRisk_zero]
    positivity
  exact tendsto_const_nhds.sub (hv.div h0 hn)

theorem feasibleFullR2_subcapacity_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hp : Tendsto (fun C => feasibleFullAPVariance C (K C)) atTop
      (𝓝 (feasibleSubcapacityAPVariance κ))) :
    Tendsto (fun C => feasibleFullR2 C (K C) s) atTop
      (𝓝 (feasibleSubcapacityR2 κ s)) := by
  exact tendsto_const_nhds.sub ((feasibleFullMSE_fixed_limit (s := s) hκ hκ1 hr).div hp
    (feasibleSubcapacityAPVariance_pos hκ).ne')

theorem feasibleFullEV_subcapacity_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ)
    (hv : Tendsto (fun C => feasibleFullResidualVariance C (K C) s) atTop
      (𝓝 (feasibleSubcapacityCenteredRisk κ s)))
    (hp : Tendsto (fun C => feasibleFullAPVariance C (K C)) atTop
      (𝓝 (feasibleSubcapacityAPVariance κ))) :
    Tendsto (fun C => feasibleFullEV C (K C) s) atTop
      (𝓝 (feasibleSubcapacityEV κ s)) := by
  exact tendsto_const_nhds.sub (hv.div hp (feasibleSubcapacityAPVariance_pos hκ).ne')

end
end NRRGProportionalCutoff
