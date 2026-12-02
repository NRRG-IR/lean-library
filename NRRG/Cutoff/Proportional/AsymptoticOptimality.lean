import NRRG.Cutoff.Proportional.AsymptoticMinimizingSequences

/-! # Asymptotic Optimality -/

open Filter
open scoped Topology BigOperators

namespace NRRGProportionalCutoff
noncomputable section

/-- Divergence of a moving harmonic head at the critical exponent. -/
theorem proportional_moving_powerSum_tendsto_atTop
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C : ℕ => powerSum C (s C)) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendsto_atTop.1 (powerSum_tendsto_atTop_of_le_one (s := 1) le_rfl) (M + 1))
  have hhead : M < harmonic N 1 := by
    rw [harmonic_eq_powerSum]
    linarith [hN N le_rfl]
  have hcont : ContinuousAt (fun t : ℝ => harmonic N t) 1 :=
    (principal_harmonic_continuous_exponent N).continuousAt
  have hlim := hcont.tendsto.comp hs
  filter_upwards [hlim.eventually (lt_mem_nhds hhead), eventually_ge_atTop N] with C hC hNC
  rw [← harmonic_eq_powerSum]
  exact le_trans (le_of_lt hC) (principal_harmonic_mono_cutoff (s C) hNC)

/-- Moving exponents approaching one have asymptotically unit amplification. -/
theorem proportional_moving_normalizedTotal_tendsto
    {K : ℕ → ℕ} {κ : ℝ} (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => normalizedTotal C (K C) (s C)) atTop (𝓝 1) := by
  obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
  apply Metric.tendsto_nhds.2
  intro e he
  have hc : ContinuousAt (fun t : ℝ => κ ^ t) 0 :=
    continuousAt_const.rpow continuousAt_id (Or.inl (by linarith))
  have ht : Tendsto (fun t : ℝ => κ ^ t) (𝓝 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using hc.tendsto
  obtain ⟨d, hd, hball⟩ := Metric.tendsto_nhds_nhds.1 ht (e / 2) (by positivity)
  let a : ℝ := min (d / 2) (1 / 2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have had : a < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  have hpow := hball (show dist a 0 < d by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact had)
  rw [Real.dist_eq] at hpow
  have hfixed := normalizedTotal_fixed_limit hκ (show 0 ≤ 1 - a by linarith) hr
  rw [ite_eq_left (show 1 - a < 1 by linarith), show 1 - (1 - a) = a by ring] at hfixed
  filter_upwards [hCK, eventually_ge_atTop (1 : ℕ),
    hs.eventually (lt_mem_nhds (show 1 - a < 1 by linarith)),
    Metric.tendsto_nhds.1 hfixed (e / 2) (by positivity)] with C hck hcN hsc hf
  rw [Real.dist_eq] at hf ⊢
  have hlo := normalizedTotal_ge_one hcN hck (s C)
  have hup := normalizedTotal_antitone hcN hck hsc.le
  exact abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hf).2, (abs_lt.mp hpow).2]⟩

/-- The normalized square mass vanishes along moving critical exponents. -/
theorem proportional_moving_normalizedSquareMass_tendsto
    {K : ℕ → ℕ} {κ : ℝ} (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => normalizedSquareMass C (K C) (s C)) atTop (𝓝 0) := by
  obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
  have h := (proportional_moving_normalizedTotal_tendsto hκ hr s hs).div_atTop
    (proportional_moving_powerSum_tendsto_atTop s hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Filter.Eventually.of_forall fun C => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_
  filter_upwards [hCK, eventually_ge_atTop (1 : ℕ),
    hs.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with C hck hc hsc
  rw [normalizedSquareMass_eq hck, normalizedTotal_eq hck]
  have hc' := powerSum_pos hc (s C)
  rw [pow_two, ← div_div]
  apply div_le_div_of_nonneg_right _ hc'.le
  apply div_le_div_of_nonneg_right _ hc'.le
  unfold powerSum
  apply Finset.sum_le_sum
  intro i _
  exact Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by linarith)

/-- Sufficiency of convergence to one for optimal proportional risk. -/
theorem proportional_finiteMSE_tendsto_floor_of_tendsto_one
    {K : ℕ → ℕ} {κ : ℝ} (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun C => finiteMSE C (K C) (s C)) atTop (𝓝 (floorRisk κ)) := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have hk : 0 < κ := by linarith
  have ha := proportional_moving_normalizedTotal_tendsto hκ hr s hs
  have hv := populationCorrection_limit hK ha
    (proportional_moving_normalizedSquareMass_tendsto hκ hr s hs)
  have hp := proxyMSE_tendsto_of_weight_limits hK hCK (reciprocal_cutoff_ratio hk.ne' hr) ha hv
  have he : (1 / κ) ^ 2 * ((1 : ℝ) ^ 2 / 3 - 1 / 2 + 1 / 5) +
      (1 / κ / 2 - (1 / κ) ^ 2 / 3) * 0 = floorRisk κ := by
    unfold floorRisk
    ring
  rw [he] at hp
  exact finiteMSE_tendsto_of_proxy hK hCK hr (by unfold floorRisk; positivity) hp

/-- Complete unconditional geometric characterization of proportional optimality. -/
theorem proportional_excess_risk_zero_iff_tendsto_one
    {K : ℕ → ℕ} {κ : ℝ} (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (s : ℕ → ℝ) :
    Tendsto (proportionalExcessRisk K s) atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 1) := by
  constructor
  · exact proportional_excess_risk_tendsto_one hκ hr s
  · intro hs
    exact (proportional_excess_risk_zero_iff hκ hr s).2
      (proportional_finiteMSE_tendsto_floor_of_tendsto_one hκ hr s hs)

end
end NRRGProportionalCutoff
