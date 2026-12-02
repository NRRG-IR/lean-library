import NRRG.Calibration.Feasible.Subcapacity.Reduction

/-! Collection I — Phase IV.10B.1: limiting subcapacity reduction measures. -/
namespace NRRGProportionalCutoff
noncomputable section

def feasibleSubcapacityAPVariance (κ : ℝ) : ℝ := 4*κ^2/45

def feasibleSubcapacityV0 (κ s : ℝ) : ℝ :=
  1 - feasibleSubcapacityCenteredRisk κ s / feasibleSubcapacityCenteredRisk κ 0

def feasibleSubcapacityR2 (κ s : ℝ) : ℝ :=
  1 - feasibleSubcapacityRisk κ s / feasibleSubcapacityAPVariance κ

def feasibleSubcapacityEV (κ s : ℝ) : ℝ :=
  1 - feasibleSubcapacityCenteredRisk κ s / feasibleSubcapacityAPVariance κ

theorem feasibleSubcapacityAPVariance_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < feasibleSubcapacityAPVariance κ := by
  unfold feasibleSubcapacityAPVariance
  positivity

theorem feasibleSubcapacityV0_zero {κ : ℝ} (hκ : 0 < κ) :
    feasibleSubcapacityV0 κ 0 = 0 := by
  unfold feasibleSubcapacityV0
  have hn : feasibleSubcapacityCenteredRisk κ 0 ≠ 0 := by
    rw [feasibleSubcapacityCenteredRisk_zero]
    positivity
  rw [div_self hn, sub_self]

theorem feasibleSubcapacityV0_canonical {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    feasibleSubcapacityV0 κ (feasibleCanonicalDegree κ) = -15/16 := by
  unfold feasibleSubcapacityV0
  rw [feasibleSubcapacityCenteredRisk_canonical hκ hκ1]
  rw [feasibleSubcapacityCenteredRisk_zero]
  field_simp [hκ.ne']; ring

theorem feasibleSubcapacityR2_zero {κ : ℝ} (hκ : 0 < κ) :
    feasibleSubcapacityR2 κ 0 = 5/8 := by
  unfold feasibleSubcapacityR2
  rw [feasibleSubcapacityRisk_zero]
  unfold feasibleSubcapacityAPVariance
  field_simp [hκ.ne']; ring

theorem feasibleSubcapacityR2_canonical {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    feasibleSubcapacityR2 κ (feasibleCanonicalDegree κ) = 55/64 := by
  unfold feasibleSubcapacityR2
  rw [feasibleSubcapacityRisk_canonical hκ hκ1]
  unfold feasibleSubcapacityAPVariance
  field_simp [hκ.ne']; ring

theorem feasibleSubcapacityEV_zero {κ : ℝ} (hκ : 0 < κ) :
    feasibleSubcapacityEV κ 0 = 15/16 := by
  unfold feasibleSubcapacityEV
  rw [feasibleSubcapacityCenteredRisk_zero]
  unfold feasibleSubcapacityAPVariance
  field_simp [hκ.ne']; ring

theorem feasibleSubcapacityEV_canonical {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    feasibleSubcapacityEV κ (feasibleCanonicalDegree κ) = 225/256 := by
  unfold feasibleSubcapacityEV
  rw [feasibleSubcapacityCenteredRisk_canonical hκ hκ1]
  unfold feasibleSubcapacityAPVariance
  field_simp [hκ.ne']; ring

theorem feasibleSubcapacityEV_R2_gap {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    feasibleSubcapacityEV κ s - feasibleSubcapacityR2 κ s =
      feasibleSubcapacityBias κ s ^ 2 / feasibleSubcapacityAPVariance κ := by
  unfold feasibleSubcapacityEV feasibleSubcapacityR2 feasibleSubcapacityCenteredRisk
  have hn := (feasibleSubcapacityAPVariance_pos hκ).ne'
  field_simp [hn]; ring

theorem feasibleSubcapacityEV_V0 {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    feasibleSubcapacityEV κ s = 15/16 + feasibleSubcapacityV0 κ s / 16 := by
  unfold feasibleSubcapacityEV feasibleSubcapacityV0 feasibleSubcapacityAPVariance
  rw [feasibleSubcapacityCenteredRisk_zero]
  field_simp [hκ.ne']; ring

theorem feasibleSubcapacityCenteredRisk_zero_strict {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hs : s ≠ 0) :
    feasibleSubcapacityCenteredRisk κ 0 < feasibleSubcapacityCenteredRisk κ s := by
  rw [feasibleSubcapacityCenteredRisk_zero]
  exact lt_of_le_of_ne (feasibleSubcapacityCenteredRisk_lower κ s)
    (fun he => hs ((feasibleSubcapacityCenteredRisk_eq_floor_iff hκ hκ1 s).mp he.symm))

theorem feasibleSubcapacityV0_zero_strict {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hs : s ≠ 0) :
    feasibleSubcapacityV0 κ s < feasibleSubcapacityV0 κ 0 := by
  have hp : 0 < feasibleSubcapacityCenteredRisk κ 0 := by
    rw [feasibleSubcapacityCenteredRisk_zero]
    positivity
  unfold feasibleSubcapacityV0
  have h := div_lt_div_of_pos_right (feasibleSubcapacityCenteredRisk_zero_strict hκ hκ1 hs) hp
  linarith

theorem feasibleSubcapacityEV_zero_strict {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hs : s ≠ 0) :
    feasibleSubcapacityEV κ s < feasibleSubcapacityEV κ 0 := by
  unfold feasibleSubcapacityEV
  have h := div_lt_div_of_pos_right (feasibleSubcapacityCenteredRisk_zero_strict hκ hκ1 hs)
    (feasibleSubcapacityAPVariance_pos hκ)
  linarith

theorem feasibleSubcapacityR2_canonical_strict {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1) (hs : s ≠ feasibleCanonicalDegree κ) :
    feasibleSubcapacityR2 κ s < feasibleSubcapacityR2 κ (feasibleCanonicalDegree κ) := by
  unfold feasibleSubcapacityR2
  have h := div_lt_div_of_pos_right (feasibleSubcapacityRisk_canonical_strict hκ hκ1 hs)
    (feasibleSubcapacityAPVariance_pos hκ)
  linarith

end
end NRRGProportionalCutoff
