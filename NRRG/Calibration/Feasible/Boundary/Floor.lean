import NRRG.Calibration.Feasible.Core.UnifiedProportional

/-! Collection I — Phase III.1: uniform feasible boundary risk floor. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Uniform risk floor, including the capacity boundary. -/
theorem feasibleFullMSE_eventually_ge_feasible_floor {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, ∀ s : ℝ, κ^2 / 80 - ε ≤ feasibleFullMSE C (K C) s := by
  let L : ℝ := κ^2 / 80
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let η : ℝ := ε / (2 * (L + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  have heq : η * (L + 1) = ε / 2 := by
    dsimp [η]
    field_simp [show L + 1 ≠ 0 by linarith]
  have hηL : η * L ≤ ε / 2 := by nlinarith only [heq, hη]
  have hgap : L - ε < L / (1 + η) := by
    apply (lt_div_iff₀ (show 0 < 1 + η by positivity)).mpr
    have hp : 0 ≤ ε * η := mul_nonneg hε.le hη.le
    nlinarith only [hηL, hp, hε]
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  have hf := feasibleFiniteRiskFloor_tendsto hκ hr
  have hb := apErrorBound_tendsto_zero hK hr
  have ht : Tendsto (fun C => (feasibleFiniteRiskFloor C (K C) -
      (1 + η⁻¹) * apErrorBound C (K C)) / (1 + η)) atTop (𝓝 (L / (1 + η))) := by
    simpa only [mul_zero, sub_zero, L] using
      (hf.sub (hb.const_mul (1 + η⁻¹))).div_const (1 + η)
  filter_upwards [ht.eventually (lt_mem_nhds hgap), hKC,
    eventually_ge_atTop (1 : ℕ), hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hl hc hC hk
  intro s
  have hp := feasibleFullProxyMSE_ge_floor hk hc s
  have hs := (feasibleFullMSE_proxy_sandwich hC hk hc s η hη).2
  have hh := (lt_div_iff₀ (show 0 < 1 + η by positivity)).mp hl
  change L - ε ≤ feasibleFullMSE C (K C) s
  apply le_of_mul_le_mul_left _ (show 0 < 1 + η by positivity)
  nlinarith only [hh, hp, hs]


/-- The universal near-capacity floor holds for every moving degree. -/
theorem feasibleFullMSE_near_capacity_eventually_ge_floor
    {K : ℕ → ℕ} {s : ℕ → ℝ}
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, 1 / 80 - ε ≤ feasibleFullMSE C (K C) (s C) := by
  have h := feasibleFullMSE_eventually_ge_feasible_floor (by norm_num : (0 : ℝ) < 1) hKC hr hε
  filter_upwards [h] with C hc
  simpa only [one_pow] using hc (s C)

end
end NRRGProportionalCutoff
