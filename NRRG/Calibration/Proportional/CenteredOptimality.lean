import NRRG.Calibration.Proportional.CenteredUniformGap

/-! Phase IV.9B.4: global centered optimality and unified proportional equilibrium. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Global centered risk infimum, without an attainment assumption. -/
def proportionalCenteredInfimum (K : ℕ → ℕ) (C : ℕ) : ℝ :=
  sInf (Set.range (fun s : ℝ => finiteCalibrationResidualVariance C (K C) s))

/-- Excess centered risk above the global finite infimum. -/
def proportionalCenteredExcess (K : ℕ → ℕ) (s : ℕ → ℝ) (C : ℕ) : ℝ :=
  finiteCalibrationResidualVariance C (K C) (s C) - proportionalCenteredInfimum K C

theorem proportional_centered_range_bddBelow (K : ℕ → ℕ) (C : ℕ) :
    BddBelow (Set.range (fun s : ℝ => finiteCalibrationResidualVariance C (K C) s)) := by
  refine ⟨0, ?_⟩
  rintro y ⟨s, rfl⟩
  exact finiteCalibrationResidualVariance_nonneg C (K C) s

theorem proportional_centered_infimum_le (K : ℕ → ℕ) (C : ℕ) (s : ℝ) :
    proportionalCenteredInfimum K C ≤ finiteCalibrationResidualVariance C (K C) s := by
  unfold proportionalCenteredInfimum
  exact csInf_le (proportional_centered_range_bddBelow K C) ⟨s, rfl⟩

theorem proportional_centered_excess_nonneg (K : ℕ → ℕ) (s : ℕ → ℝ) (C : ℕ) :
    0 ≤ proportionalCenteredExcess K s C := by
  exact sub_nonneg.mpr (proportional_centered_infimum_le K C (s C))

/-- The uniform lower bound passes to the infimum. -/
theorem proportional_centered_infimum_eventual_lower {K : ℕ → ℕ} {κ T : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hT : T < centeredFloorRisk κ) :
    ∀ᶠ C in atTop, T ≤ proportionalCenteredInfimum K C := by
  filter_upwards [proportional_centeredResidual_uniform_floor hκ hr hT] with C hC
  unfold proportionalCenteredInfimum
  apply le_csInf
  · exact ⟨_, ⟨(0 : ℝ), rfl⟩⟩
  · rintro y ⟨s, rfl⟩
    exact hC s

/-- Global centered infimum convergence over all real degrees. -/
theorem proportional_centered_infimum_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (proportionalCenteredInfimum K) atTop (𝓝 (centeredFloorRisk κ)) := by
  have hbase : Tendsto (fun C => finiteCalibrationResidualVariance C (K C) 1)
      atTop (𝓝 (centeredFloorRisk κ)) :=
    proportional_calibration_residualVariance_tendsto hκ hr (fun _ => 1) tendsto_const_nhds
  apply Metric.tendsto_nhds.2
  intro e he
  filter_upwards [proportional_centered_infimum_eventual_lower hκ hr
      (show centeredFloorRisk κ - e / 2 < centeredFloorRisk κ by linarith),
    Metric.tendsto_nhds.1 hbase e he] with C hlo hup
  rw [Real.dist_eq] at hup ⊢
  have hle := proportional_centered_infimum_le K C 1
  have hh := (abs_lt.mp hup).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Uniform degree separation gives necessity, and moving critical limits give sufficiency. -/
theorem proportional_centered_risk_tendsto_iff {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (fun C => finiteCalibrationResidualVariance C (K C) (s C))
      atTop (𝓝 (centeredFloorRisk κ)) ↔ Tendsto s atTop (𝓝 1) := by
  constructor
  · intro hs
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨d, hd, hg⟩ := proportional_centeredResidual_uniform_gap hκ hr e he
    filter_upwards [hg, Metric.tendsto_nhds.1 hs d hd] with C hgap hclose
    rw [Real.dist_eq] at hclose ⊢
    by_contra! hbad
    have hl := hgap (s C) hbad
    have hu := (abs_lt.mp hclose).2
    linarith
  · exact proportional_calibration_residualVariance_tendsto hκ hr s

/-- Vanishing centered excess risk characterizes precisely the moving critical degrees. -/
theorem proportional_centered_excess_zero_iff {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (proportionalCenteredExcess K s) atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 1) := by
  have hi := proportional_centered_infimum_tendsto hκ hr
  constructor
  · intro h
    have hh := h.add hi
    rw [zero_add] at hh
    apply (proportional_centered_risk_tendsto_iff hκ hr s).1
    apply hh.congr'
    filter_upwards with C
    unfold proportionalCenteredExcess
    ring
  · intro hs
    have h := (proportional_centered_risk_tendsto_iff hκ hr s).2 hs
    change Tendsto (fun C : ℕ =>
      finiteCalibrationResidualVariance C (K C) (s C) -
        proportionalCenteredInfimum K C) atTop (𝓝 0)
    simpa only [sub_self] using h.sub hi

/-- The canonical explained variance limit is equivalent to critical degree convergence. -/
theorem proportional_calibration_EV_tendsto_iff {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (fun C => finiteCalibrationEV C (K C) (s C)) atTop (𝓝 (15 / 16)) ↔
      Tendsto s atTop (𝓝 1) :=
  (proportional_calibration_EV_tendsto_iff_residualVariance hκ hr s).trans
    (proportional_centered_risk_tendsto_iff hκ hr s)

/-- All five limiting objectives characterize the same critical degree sequences. -/
theorem proportional_calibration_unified_equilibrium {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    (Tendsto (fun C => finiteMSE C (K C) (s C)) atTop (𝓝 (floorRisk κ)) ↔ Tendsto s atTop (𝓝 1)) ∧
    (Tendsto (fun C => finiteCalibrationResidualVariance C (K C) (s C)) atTop
        (𝓝 (centeredFloorRisk κ)) ↔ Tendsto s atTop (𝓝 1)) ∧
    (Tendsto (fun C => finiteCalibrationZeroReduction C (K C) (s C)) atTop
        (𝓝 (5 / 6)) ↔ Tendsto s atTop (𝓝 1)) ∧
    (Tendsto (fun C => finiteCalibrationR2 C (K C) (s C)) atTop (𝓝 (5 / 8)) ↔ Tendsto s atTop
        (𝓝 1)) ∧
    (Tendsto (fun C => finiteCalibrationEV C (K C) (s C)) atTop (𝓝 (15 / 16)) ↔ Tendsto s atTop
        (𝓝 1)) := by
  exact ⟨⟨proportional_optimal_risk_tendsto_one hκ hr s,
      proportional_finiteMSE_tendsto_floor_of_tendsto_one hκ hr s⟩,
    proportional_centered_risk_tendsto_iff hκ hr s,
    proportional_calibration_ZeroReduction_tendsto_iff hκ hr s,
    proportional_calibration_R2_tendsto_iff hκ hr s,
    proportional_calibration_EV_tendsto_iff hκ hr s⟩

end
end NRRGProportionalCutoff
