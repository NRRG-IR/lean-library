import NRRG.Cutoff.PolynomialSuperlinear.Core.DegreeLimits

/-! # Global Infimum -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Original proportional-cutoff risk infimum over all real exponents. -/
def proportionalFiniteMSEInfimum (K : ℕ → ℕ) (C : ℕ) : ℝ :=
  sInf (Set.range (fun x : ℝ => finiteMSE C (K C) x))

theorem proportional_finiteMSE_range_bddBelow (K : ℕ → ℕ) (C : ℕ) :
    BddBelow (Set.range (fun x : ℝ => finiteMSE C (K C) x)) := by
  refine ⟨0, ?_⟩
  rintro y ⟨x, rfl⟩
  exact polynomial_finiteMSE_nonnegative C (K C) x

theorem proportional_finiteMSE_infimum_nonneg (K : ℕ → ℕ) (C : ℕ) :
    0 ≤ proportionalFiniteMSEInfimum K C := by
  unfold proportionalFiniteMSEInfimum
  apply le_csInf
  · exact ⟨_, ⟨(0 : ℝ), rfl⟩⟩
  · rintro y ⟨x, rfl⟩
    exact polynomial_finiteMSE_nonnegative C (K C) x

theorem proportional_finiteMSE_infimum_le (K : ℕ → ℕ) (C : ℕ) (x : ℝ) :
    proportionalFiniteMSEInfimum K C ≤ finiteMSE C (K C) x := by
  unfold proportionalFiniteMSEInfimum
  exact csInf_le (proportional_finiteMSE_range_bddBelow K C) ⟨x, rfl⟩

/-- The fixed reciprocal-rank exponent realizes the limiting floor. -/
theorem proportional_finiteMSE_one_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => finiteMSE C (K C) 1) atTop (𝓝 (floorRisk κ)) := by
  have hbase := finiteMSE_fixed_limit hκ (s := 1) zero_le_one hr
  rw [limitingRisk_at_one realZeta (show κ ≠ 0 by linarith)] at hbase
  exact hbase

/-- The uniform floor passes to the infimum without attainment. -/
theorem proportional_finiteMSE_infimum_eventual_lower {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ C in atTop, floorRisk κ - e ≤ proportionalFiniteMSEInfimum K C := by
  filter_upwards [finiteMSE_uniform_floor hκ hr he] with C hC
  unfold proportionalFiniteMSEInfimum
  apply le_csInf
  · exact ⟨_, ⟨(0 : ℝ), rfl⟩⟩
  · rintro y ⟨x, rfl⟩
    exact hC x

/-- Unconditional global optimal value convergence over all real exponents. -/
theorem proportional_finiteMSE_infimum_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (proportionalFiniteMSEInfimum K) atTop (𝓝 (floorRisk κ)) := by
  apply Metric.tendsto_nhds.2
  intro e he
  filter_upwards [proportional_finiteMSE_infimum_eventual_lower hκ hr (e / 2) (by linarith),
    Metric.tendsto_nhds.1 (proportional_finiteMSE_one_tendsto hκ hr) e he] with C hlo hup
  rw [Real.dist_eq] at hup ⊢
  have hle := proportional_finiteMSE_infimum_le K C 1
  have hh := (abs_lt.mp hup).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Explicit positive limit of the original global risk infimum. -/
theorem proportional_finiteMSE_infimum_explicit_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (proportionalFiniteMSEInfimum K) atTop (𝓝 (1 / (30 * κ ^ 2))) := by
  exact proportional_finiteMSE_infimum_tendsto hκ hr

end
end NRRGProportionalCutoff
