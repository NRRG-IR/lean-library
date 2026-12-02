import NRRG.Calibration.Feasible.Boundary.WeightLimits

/-! Collection I — Phase III.3B.1: uniform increasing-power sum bounds. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Integral comparison uniform in the positive power. -/
theorem movingPowerSum_bounds (N : ℕ) {p : ℝ} (hp : 0 < p) :
    (N : ℝ) ^ (p + 1) / (p + 1) ≤ powerSum N (-p) ∧
    powerSum N (-p) ≤ (N : ℝ) ^ (p + 1) / (p + 1) + (N : ℝ) ^ p := by
  have hm : MonotoneOn (fun x : ℝ => x ^ p) (Set.Icc 0 (0 + (N : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow hx.1 hxy hp.le
  have hi : (∫ x in (0 : ℝ)..0 + (N : ℝ), x ^ p) =
      (N : ℝ) ^ (p + 1) / (p + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < p))]
    simp [Real.zero_rpow (show p + 1 ≠ 0 by positivity)]
  have hl : (∑ i ∈ Finset.range N, (i : ℝ) ^ p) ≤
      (N : ℝ) ^ (p + 1) / (p + 1) := by
    rw [← hi]
    simpa [add_comm] using MonotoneOn.sum_le_integral hm
  have hu : (N : ℝ) ^ (p + 1) / (p + 1) ≤ powerSum N (-p) := by
    rw [← hi]
    simpa [powerSum, add_comm] using MonotoneOn.integral_le_sum hm
  have ht : powerSum N (-p) =
      (∑ i ∈ Finset.range N, (i : ℝ) ^ p) + (N : ℝ) ^ p := by
    have he : (∑ i ∈ Finset.range (N + 1), (i : ℝ) ^ p) =
        powerSum N (-p) := by
      rw [Finset.sum_range_succ']
      simp [powerSum, Real.zero_rpow hp.ne', Nat.cast_add, add_comm]
    rw [← he, Finset.sum_range_succ]
  refine ⟨hu, ?_⟩
  rw [ht]
  gcongr

/-- The relative integral approximation error is at most (p+1)/N. -/
theorem movingPowerSum_scaled_bounds {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 0 < p) :
    1 ≤ powerSum N (-p) / ((N : ℝ) ^ (p + 1) / (p + 1)) ∧
    powerSum N (-p) / ((N : ℝ) ^ (p + 1) / (p + 1)) ≤
      1 + (p + 1) / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : 0 < (N : ℝ) ^ (p + 1) / (p + 1) := by positivity
  obtain ⟨hl, hu⟩ := movingPowerSum_bounds N hp
  constructor
  · exact (le_div_iff₀ hd).2 (by simpa only [one_mul] using hl)
  · apply (div_le_iff₀ hd).2
    calc
      powerSum N (-p) ≤ (N : ℝ) ^ (p + 1) / (p + 1) + (N : ℝ) ^ p := hu
      _ = (1 + (p + 1) / (N : ℝ)) * ((N : ℝ) ^ (p + 1) / (p + 1)) := by
        rw [Real.rpow_add hn, Real.rpow_one]
        field_simp [hn.ne', show p + 1 ≠ 0 by positivity]

/-- Moving powers with sublinear growth have asymptotically exact integral normalization. -/
theorem movingPowerSum_scaled_tendsto {N : ℕ → ℕ} {p : ℕ → ℝ}
    (hN : ∀ᶠ C in atTop, 0 < N C)
    (hp : ∀ᶠ C in atTop, 0 < p C)
    (hr : Tendsto (fun C => (p C + 1) / (N C : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun C => powerSum (N C) (-p C) /
      ((N C : ℝ) ^ (p C + 1) / (p C + 1))) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he := Metric.tendsto_nhds.1 hr ε hε
  filter_upwards [hN, hp, he] with C hn hpos he
  obtain ⟨hl, hu⟩ := movingPowerSum_scaled_bounds hn hpos
  rw [Real.dist_eq, sub_zero] at he
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hl, hε], by linarith only [hu, (abs_lt.mp he).2]⟩

end
end NRRGProportionalCutoff
