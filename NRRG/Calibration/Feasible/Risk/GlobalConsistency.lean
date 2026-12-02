import NRRG.Calibration.Feasible.Uniform.LowerBound

/-! Collection I — Phase II.6D: global optimality and degree consistency. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

def feasibleOptimalRisk (C K : ℕ) : ℝ :=
  sInf (Set.range (feasibleFullMSE C K))

theorem feasibleFullMSE_nonneg_global (C K : ℕ) (s : ℝ) :
    0 ≤ feasibleFullMSE C K s := by
  unfold feasibleFullMSE feasibleCalibrationMean finiteCalibrationMean maskMean
  positivity

theorem feasibleCanonicalRisk_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullMSE C (K C) (feasibleCanonicalDegree κ))
      atTop (𝓝 (κ^2 / 80)) := by
  rw [← feasibleSubcapacityRisk_canonical hκ hκ1]
  exact feasibleFullMSE_fixed_limit hκ hκ1 hr

theorem feasibleOptimalRisk_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleOptimalRisk C (K C)) atTop (𝓝 (κ^2 / 80)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hl := feasibleFullMSE_eventually_ge_canonical_floor hκ hκ1 hr (show 0 < ε / 2 by positivity)
  have hu := Metric.tendsto_nhds.1 (feasibleCanonicalRisk_tendsto hκ hκ1 hr) ε hε
  filter_upwards [hl, hu] with C hl hu
  have hb : BddBelow (Set.range (feasibleFullMSE C (K C))) :=
    ⟨0, fun x ⟨s, hs⟩ => by rw [← hs]; exact feasibleFullMSE_nonneg_global C (K C) s⟩
  have hlo : κ^2 / 80 - ε / 2 ≤ feasibleOptimalRisk C (K C) :=
    le_csInf ⟨_, ⟨0, rfl⟩⟩ (fun x ⟨s, hs⟩ => by rw [← hs]; exact hl s)
  have hhi : feasibleOptimalRisk C (K C) ≤ feasibleFullMSE C (K C) (feasibleCanonicalDegree κ) :=
    csInf_le hb ⟨_, rfl⟩
  rw [Real.dist_eq] at hu ⊢
  have hh := (abs_lt.mp hu).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The reverse MSE transfer follows from the same symmetric sandwich. -/
theorem feasibleProxy_tendsto_of_actual {K : ℕ → ℕ} {s : ℕ → ℝ} {κ L : ℝ}
    (hK : Tendsto K atTop atTop) (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hL : 0 ≤ L)
    (ha : Tendsto (fun C => feasibleFullMSE C (K C) (s C)) atTop (𝓝 L)) :
    Tendsto (fun C => feasibleFullProxyMSE C (K C) (s C)) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / (4 * (L + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  have heq : η * (L + 1) = ε / 4 := by
    dsimp [η]
    field_simp [show L + 1 ≠ 0 by linarith]
  have hηL : η * L ≤ ε / 4 := by nlinarith
  have hp := Metric.tendsto_nhds.1 ha (ε / (4 * (1 + η))) (by positivity)
  have hb := Metric.tendsto_nhds.1 (apErrorBound_tendsto_zero hK hr)
    (ε / (4 * (1 + η⁻¹))) (by positivity)
  filter_upwards [hp, hb, hKC, eventually_ge_atTop (1 : ℕ),
    hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hp hb hck hc hk
  rw [Real.dist_eq, sub_zero] at hb
  rw [Real.dist_eq] at hp ⊢
  have hp' := abs_lt.mp hp
  have hf := feasibleFullMSE_proxy_sandwich hc hk hck (s C) η hη
  have he : (1 + η⁻¹) * apErrorBound C (K C) < ε / 4 := by
    have h := (lt_div_iff₀ (show 0 < 4 * (1 + η⁻¹) by positivity)).mp (abs_lt.mp hb).2
    nlinarith
  have hpu := (lt_div_iff₀ (show 0 < 4 * (1 + η) by positivity)).mp hp'.2
  have hsmall : ε / (4 * (1 + η)) ≤ ε / 4 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  apply abs_lt.mpr
  constructor
  · by_contra! ht
    have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 + η by positivity)
    have hpos : 0 ≤ η * ε := mul_nonneg hη.le hε.le
    nlinarith [hf.1, hp'.1]
  · nlinarith [hf.2]

theorem feasibleOptimalDegree_tendsto {K : ℕ → ℕ} {s : ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (ha : Tendsto (fun C => feasibleFullMSE C (K C) (s C)) atTop (𝓝 (κ ^ 2 / 80))) :
    Tendsto s atTop (𝓝 (feasibleCanonicalDegree κ)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ)] with C hc hp
    have hp' : (0 : ℝ) < C := by exact_mod_cast hp
    have hh : (K C : ℝ) < C := by
      simpa only [one_mul] using (div_lt_iff₀ hp').mp hc
    exact_mod_cast hh.le
  have hp := feasibleProxy_tendsto_of_actual hK hKC hr (by positivity) ha
  have hf := feasibleFiniteRiskFloor_tendsto hκ hr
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
  have hb : Tendsto (fun C => ((K C : ℝ) / C) * hitMoment (K C) 3) atTop
      (𝓝 (κ * (1 / 4))) := hr.mul h3K
  have hnum : Tendsto (fun C => d C + ((K C : ℝ) / C) * hitMoment (K C) 3) atTop
      (𝓝 (κ * (1 / 4))) := by
    simpa only [zero_add] using hd.add hb
  have hprod : Tendsto (fun C => hitMoment (K C) 2 * feasibleFullTotal C (K C) (s C)) atTop
      (𝓝 (κ * (1 / 4))) := by
    simpa only [d, sub_add_cancel] using hnum
  have hquot := hprod.div h2K (by norm_num)
  have hval : κ * (1 / 4) / (1 / 3 : ℝ) = 3 * κ / 4 := by ring
  rw [hval] at hquot
  apply feasibleMovingDegree_tendsto_of_amplitude_unconditional hκ hκ1 hr
  apply hquot.congr'
  filter_upwards [hK.eventually (eventually_ge_atTop (1 : ℕ))] with C hc
  have hm := feasibleHitMoment_two_pos (show 0 < K C by omega)
  change hitMoment (K C) 2 * feasibleFullTotal C (K C) (s C) / hitMoment (K C) 2 = _
  exact mul_div_cancel_left₀ _ hm.ne'

end
end NRRGProportionalCutoff
