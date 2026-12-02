import NRRG.Calibration.Feasible.Surplus.OptimalValue

/-! Collection I — Phase III.6B: moving-degree risk convergence and equivalence. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- The refined limiting risk is continuous below the critical degree. -/
theorem feasibleSurplusRefinedRisk_continuousAt (d : ℕ) {u : ℝ}
    (hu : u < 1 / 2) : ContinuousAt (feasibleSurplusRefinedRisk d) u := by
  unfold feasibleSurplusRefinedRisk feasibleRefinedRisk
  have h₁ : 1-2*u ≠ 0 := by linarith
  have h₂ : 1-u ≠ 0 := by linarith
  fun_prop

/-- Pairwise actual-risk convergence also holds along convergent moving degrees. -/
theorem feasibleFullMSE_surplus_moving_pairwise (d : ℕ) {u : ℝ}
    (hu : u < 1 / 2) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 u)) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullMSE C (C+d) (s C)-feasibleFullMSE C (C+d) u))
      atTop (𝓝 0) := by
  let r : ℝ := (1/2-u)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hb : u+r < 1/2 := by dsimp [r]; linarith
  have hab : u-r ≤ u+r := by linarith
  have hc := Metric.tendsto_nhds.1 hs r hr
  have hf : Tendsto (fun C : ℕ => feasibleSurplusRefinedRisk d (s C))
      atTop (𝓝 (feasibleSurplusRefinedRisk d u)) :=
    (feasibleSurplusRefinedRisk_continuousAt d hu).tendsto.comp hs
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨N,hN⟩ := feasibleFullMSE_surplus_refined_uniform_pairwise d hab hb (e/2) (by positivity)
  have hfe := Metric.tendsto_nhds.1 hf (e/2) (by positivity)
  filter_upwards [hc, hfe, eventually_ge_atTop N] with C hC hF hcap
  rw [Real.dist_eq] at hC hF
  obtain ⟨hl,hh⟩ := abs_lt.mp hC
  have hv := hN C hcap (s C) u (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [Real.dist_eq, sub_zero]
  obtain ⟨hv₁,hv₂⟩ := abs_lt.mp hv
  obtain ⟨hf₁,hf₂⟩ := abs_lt.mp hF
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Convergence to the canonical degree implies refined excess-risk convergence. -/
theorem feasibleFullMSE_surplus_degree_excess_tendsto (d : ℕ) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2 * (1 + (d : ℝ) * (1 - u) ^ 2))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 u)) :
    Tendsto (fun C : ℕ => (C : ℝ)*
      (feasibleFullMSE C (C+d) (s C)-feasibleOptimalRisk C (C+d)))
      atTop (𝓝 0) := by
  have h := (feasibleFullMSE_surplus_moving_pairwise d hu' s hs).add
    (feasibleFullMSE_surplusCanonical_excess_tendsto d hu hu' he)
  rw [add_zero] at h
  have hk : Tendsto (fun _ : ℕ => (1/6 : ℝ)) atTop (𝓝 (1/6 : ℝ)) := tendsto_const_nhds
  have h' := hk.mul h
  rw [mul_zero] at h'
  convert h' using 1
  funext C
  ring

/-- Canonical degree convergence is equivalent to refined actual-risk consistency. -/
theorem feasibleFullMSE_surplus_consistency_iff (d : ℕ) {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 2)
    (he : 2 * u * (1 - u) ^ 3 = (1 - 2 * u) ^ 2 * (1 + (d : ℝ) * (1 - u) ^ 2))
    (s : ℕ → ℝ) :
    Tendsto s atTop (𝓝 u) ↔
    Tendsto (fun C : ℕ => (C : ℝ)*
      (feasibleFullMSE C (C+d) (s C)-feasibleOptimalRisk C (C+d)))
      atTop (𝓝 0) := by
  exact ⟨feasibleFullMSE_surplus_degree_excess_tendsto d hu hu' he s,
    feasibleFullMSE_surplusApproximateMin_degree d hu hu' he s⟩

end
end NRRGProportionalCutoff
