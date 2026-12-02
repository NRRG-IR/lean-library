import NRRG.Cutoff.Proportional.GlobalInfimum

/-! # Asymptotic Minimizing Sequences -/

open Filter
open scoped Topology BigOperators

namespace NRRGProportionalCutoff
noncomputable section

def proportionalExcessRisk (K : ℕ → ℕ) (s : ℕ → ℝ) (C : ℕ) : ℝ :=
  finiteMSE C (K C) (s C) - proportionalFiniteMSEInfimum K C

theorem proportional_excess_risk_nonneg (K : ℕ → ℕ) (s : ℕ → ℝ) (C : ℕ) :
    0 ≤ proportionalExcessRisk K s C :=
  sub_nonneg.mpr (proportional_finiteMSE_infimum_le K C (s C))

theorem proportional_excess_risk_zero_iff {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (proportionalExcessRisk K s) atTop (𝓝 0) ↔
    Tendsto (fun C => finiteMSE C (K C) (s C)) atTop (𝓝 (floorRisk κ)) := by
  have hi := proportional_finiteMSE_infimum_tendsto hκ hr
  constructor
  · intro h
    have hh := h.add hi
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards with C
    unfold proportionalExcessRisk
    ring
  · intro h
    have hh := h.sub hi
    rw [sub_self] at hh
    change Tendsto (fun C : ℕ =>
      finiteMSE C (K C) (s C) - proportionalFiniteMSEInfimum K C)
      atTop (𝓝 0)
    exact hh

/-- The existing uniform gap proof does not use nonnegativity of the exponent. -/
theorem proportional_finiteMSE_uniform_gap_real {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ C in atTop,
      ∀ s : ℝ, ε ≤ |s - 1| → floorRisk κ + δ ≤ finiteMSE C (K C) s := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have hκ0 : 0 < κ := by linarith
  let e := min ε (1 / 2)
  have he0 : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  let b := 1 / κ
  let a := κ ^ (1 - (1 - e))
  let v := (1 / realZeta (1 + e)) ^ 2 / 2
  let L₁ := b ^ 2 * (a ^ 2 / 3 - a / 2 + 1 / 5) + (b / 2 - b ^ 2 / 3) * 0
  let L₂ := b ^ 2 * ((1 : ℝ) ^ 2 / 3 - 1 / 2 + 1 / 5) + (b / 2 - b ^ 2 / 3) * v
  have hL : b ^ 2 * ((1 : ℝ) ^ 2 / 3 - 1 / 2 + 1 / 5) = floorRisk κ := by
    unfold b floorRisk
    ring
  have ha : 1 < a := Real.one_lt_rpow hκ (by linarith)
  have hb0 : 0 < b := one_div_pos.mpr hκ0
  have hb1 : b ≤ 1 := (div_le_iff₀ hκ0).mpr (by simpa using hκ.le)
  have hv : 0 < v := by
    have hz := realZeta_pos (show 1 < 1 + e by linarith)
    unfold v
    positivity
  have h₁ : floorRisk κ < L₁ := by
    rw [← hL]
    unfold L₁
    have heq : b ^ 2 * (a ^ 2 / 3 - a / 2 + 1 / 5) -
        b ^ 2 * ((1 : ℝ) ^ 2 / 3 - 1 / 2 + 1 / 5) =
        b ^ 2 * ((a - 1) ^ 2 / 3 + (a - 1) / 6) := by ring
    have hpos : 0 < b ^ 2 * ((a - 1) ^ 2 / 3 + (a - 1) / 6) := by
      have hh : 0 < a - 1 := sub_pos.mpr ha
      positivity
    linarith
  have h₂ : floorRisk κ < L₂ := by
    have hh := mul_le_mul_of_nonneg_left hb1 hb0.le
    have hc : 0 < b / 2 - b ^ 2 / 3 := by nlinarith only [hh, hb0]
    have hp := mul_pos hc hv
    unfold L₂
    linarith
  let δ := (min L₁ L₂ - floorRisk κ) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr (lt_min h₁ h₂)) (by norm_num)
  have ht₁ : floorRisk κ + δ < L₁ := by
    have hh := min_le_left L₁ L₂
    dsimp only [δ]
    linarith
  have ht₂ : floorRisk κ + δ < L₂ := by
    have hh := min_le_right L₁ L₂
    dsimp only [δ]
    linarith
  have hb := reciprocal_cutoff_ratio hκ0.ne' hr
  have hA := normalizedTotal_fixed_limit hκ (show 0 ≤ 1 - e by linarith) hr
  rw [ite_eq_left (show 1 - e < 1 by linarith)] at hA
  have hlim₁ : Tendsto (fun C => proxyProfile C ((C : ℝ) / (K C : ℝ))
      (normalizedTotal C (K C) (1 - e)) 0) atTop (𝓝 L₁) :=
    proxyProfile_tendsto hb hA tendsto_const_nhds
  have hlim₂ : Tendsto (fun C => proxyProfile C ((C : ℝ) / (K C : ℝ))
      1 v) atTop (𝓝 L₂) :=
    proxyProfile_tendsto hb tendsto_const_nhds tendsto_const_nhds
  have hbelow := eventual_finiteMSE_lower hκ hr ht₁ (fun s => s ≤ 1 - e) _ hlim₁ (by
    filter_upwards [hCK, eventually_ge_atTop (1 : ℕ),
      hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hck hc hk
    intro s hs
    exact proxyMSE_lower_profile hc hk hck (normalizedTotal_ge_one hc hck _)
      (normalizedTotal_antitone hc hck hs) (populationCorrection_nonneg hk s))
  have hlarge := tendsto_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK)
    (2 * realZeta (1 + e) ^ 4)
  have habove := eventual_finiteMSE_lower hκ hr ht₂ (fun s => 1 + e ≤ s) _ hlim₂ (by
    filter_upwards [hCK, eventually_ge_atTop (1 : ℕ), hlarge,
      hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hck hc hlarge hk
    intro s hs
    exact proxyMSE_lower_profile hc hk hck le_rfl (normalizedTotal_ge_one hc hck s)
      (populationCorrection_uniform_lower hc hk (by linarith) hs hlarge))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbelow, habove] with C hlo hup
  intro s hs
  rcases le_abs.mp (heε.trans hs) with h | h
  · exact hup s (by linarith)
  · exact hlo s (by linarith)


/-- Optimal risk forces convergence to one, even for real-valued trajectories. -/
theorem proportional_optimal_risk_tendsto_one {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ)
    (hs : Tendsto (fun C => finiteMSE C (K C) (s C)) atTop (𝓝 (floorRisk κ))) :
    Tendsto s atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨d, hd, hg⟩ := proportional_finiteMSE_uniform_gap_real hκ hr e he
  filter_upwards [hg, Metric.tendsto_nhds.1 hs d hd] with C hgap hclose
  rw [Real.dist_eq] at hclose ⊢
  by_contra! hbad
  have hl := hgap (s C) hbad
  have hu := (abs_lt.mp hclose).2
  linarith

theorem proportional_excess_risk_tendsto_one {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto (proportionalExcessRisk K s) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 1) :=
  proportional_optimal_risk_tendsto_one hκ hr s
    ((proportional_excess_risk_zero_iff hκ hr s).1 hs)

/-- The constant trajectory is asymptotically minimizing. -/
theorem proportional_one_excess_risk_tendsto_zero {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (proportionalExcessRisk K (fun _ => 1)) atTop (𝓝 0) :=
  (proportional_excess_risk_zero_iff hκ hr (fun _ => 1)).2
    (proportional_finiteMSE_one_tendsto hκ hr)

end
end NRRGProportionalCutoff
