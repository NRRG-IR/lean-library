import NRRG.Calibration.Feasible.Capacity.ExactCapacityOptimality

/-! Collection I — Phase III.3A: moving-degree boundary risk transfer and amplitude necessity. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Moving-degree harmonic limits determine actual near-capacity risk. -/
theorem feasibleFullMSE_boundary_of_weight_limits
    {K : ℕ → ℕ} {s : ℕ → ℝ} {a v : ℝ}
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1))
    (ha : Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 a))
    (hv : Tendsto (fun C => feasibleFullSquareMass C (K C) (s C)) atTop (𝓝 v))
    (hv0 : 0 ≤ v) :
    Tendsto (fun C => feasibleFullMSE C (K C) (s C)) atTop
      (𝓝 (1 / 80 + (a - 3 / 4)^2 / 3 + v / 6)) := by
  have hK := (feasible_cutoff_ratios (by norm_num : (0 : ℝ) < 1) hr).2.2.1
  have hp := feasibleFullProxyMSE_tendsto_of_weight_limits hK hKC hr ha
    (feasibleFullCorrection_limit hK ha hv)
  have hp' : Tendsto (fun C => feasibleFullProxyMSE C (K C) (s C)) atTop
      (𝓝 (1 / 80 + (a - 3 / 4)^2 / 3 + v / 6)) := by
    simpa only [one_pow, mul_one] using hp
  exact feasibleFullMSE_tendsto_of_proxy hK hKC hr (by positivity) hp'

/-- Canonical amplitude and vanishing squared mass suffice for the universal floor. -/
theorem feasibleFullMSE_boundary_canonical_of_weights
    {K : ℕ → ℕ} {s : ℕ → ℝ}
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1))
    (ha : Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 (3 / 4)))
    (hv : Tendsto (fun C => feasibleFullSquareMass C (K C) (s C)) atTop (𝓝 0)) :
    Tendsto (fun C => feasibleFullMSE C (K C) (s C)) atTop (𝓝 (1 / 80)) := by
  have h := feasibleFullMSE_boundary_of_weight_limits hKC hr ha hv (by norm_num)
  norm_num at h
  exact h

/-- Attainment of the universal floor forces canonical harmonic amplitude. -/
theorem feasibleBoundaryAmplitude_tendsto_of_optimal_risk
    {K : ℕ → ℕ} {s : ℕ → ℝ}
    (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 1))
    (ha : Tendsto (fun C => feasibleFullMSE C (K C) (s C)) atTop (𝓝 (1 / 80))) :
    Tendsto (fun C => feasibleFullTotal C (K C) (s C)) atTop (𝓝 (3 / 4)) := by
  have hK := (feasible_cutoff_ratios (by norm_num : (0 : ℝ) < 1) hr).2.2.1
  have hp := feasibleProxy_tendsto_of_actual hK hKC hr (by positivity) ha
  have hf := feasibleFiniteRiskFloor_tendsto (by norm_num : (0 : ℝ) < 1) hr
  norm_num at hf
  obtain ⟨_, h2, h3, _⟩ := hitMoment_limits
  have h2K : Tendsto (fun C => hitMoment (K C) 2) atTop (𝓝 (1 / 3 : ℝ)) := h2.comp hK
  have h3K : Tendsto (fun C => hitMoment (K C) 3) atTop (𝓝 (1 / 4 : ℝ)) := h3.comp hK
  let d : ℕ → ℝ := fun C => hitMoment (K C) 2 * feasibleFullTotal C (K C) (s C) -
    ((K C : ℝ) / C) * hitMoment (K C) 3
  have hg : Tendsto (fun C => hitMoment (K C) 2 *
      (feasibleFullProxyMSE C (K C) (s C) - feasibleFiniteRiskFloor C (K C))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using h2K.mul (hp.sub hf)
  have hd : Tendsto d atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have ht := hg.eventually (gt_mem_nhds (show (0 : ℝ) < ε^2 by positivity))
    filter_upwards [ht, hKC, hK.eventually (eventually_ge_atTop (2 : ℕ))] with C ht hc hk
    have hm := feasibleHitMoment_two_pos (show 0 < K C by omega)
    have hv := feasibleFullCorrection_nonneg (C := C) hk (s C)
    have hh : hitMoment (K C) 2 ≤ hitMoment (K C) 1 := hitMoment_antitone (K C) (by decide)
    have hn := mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hh)) hv
    have he := feasibleFullProxyMSE_completed_square hk hc (s C)
    have hfloor : hitMoment (K C) 2 * feasibleFiniteRiskFloor C (K C) =
        ((K C : ℝ) / C)^2 * (hitMoment (K C) 2 * hitMoment (K C) 4 - hitMoment (K C) 3 ^ 2) := by
      unfold feasibleFiniteRiskFloor
      field_simp [hm.ne']
    have hs : d C ^ 2 < ε^2 := by
      dsimp [d]
      nlinarith only [he, hfloor, hn, ht]
    rw [Real.dist_eq, sub_zero]
    apply abs_lt.mpr
    constructor
    · by_contra! h
      have hh := mul_nonneg (show 0 ≤ -d C - ε by linarith) (show 0 ≤ -d C + ε by linarith)
      nlinarith only [hh, hs]
    · by_contra! h
      have hh := mul_nonneg (show 0 ≤ d C - ε by linarith) (show 0 ≤ d C + ε by linarith)
      nlinarith only [hh, hs]
  have hb : Tendsto (fun C => ((K C : ℝ) / C) * hitMoment (K C) 3) atTop (𝓝 ((1 : ℝ) * (1 / 4))) :=
      hr.mul h3K
  have hnum : Tendsto (fun C => d C + ((K C : ℝ) / C) * hitMoment (K C) 3) atTop
      (𝓝 ((1 : ℝ) * (1 / 4))) := by
    simpa only [zero_add] using hd.add hb
  have hprod : Tendsto (fun C => hitMoment (K C) 2 * feasibleFullTotal C (K C) (s C)) atTop
      (𝓝 ((1 : ℝ) * (1 / 4))) := by
    simpa only [d, sub_add_cancel] using hnum
  have hquot := hprod.div h2K (by norm_num)
  have hval : (1 : ℝ) * (1 / 4) / (1 / 3 : ℝ) = 3 * (1 : ℝ) / 4 := by ring
  rw [hval] at hquot
  rw [show 3 * (1 : ℝ) / 4 = 3 / 4 by ring] at hquot
  apply hquot.congr'
  filter_upwards [hK.eventually (eventually_ge_atTop (1 : ℕ))] with C hc
  have hm := feasibleHitMoment_two_pos (show 0 < K C by omega)
  change hitMoment (K C) 2 * feasibleFullTotal C (K C) (s C) / hitMoment (K C) 2 = _
  exact mul_div_cancel_left₀ _ hm.ne'


end
end NRRGProportionalCutoff
