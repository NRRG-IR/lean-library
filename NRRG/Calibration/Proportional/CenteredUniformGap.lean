import NRRG.Calibration.Proportional.CenteredFiniteProfile

/-! Phase IV.9B.3B: global centered lower bounds and uniform degree separation. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

def centeredFloorRisk (κ : ℝ) : ℝ := 1 / (180 * κ ^ 2)

/-- Transfer any eventual strict lower profile through the centered sandwich. -/
theorem eventual_centeredResidual_lower {K : ℕ → ℕ} {κ L T : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hTL : T < L) (P : ℝ → Prop) (profile : ℕ → ℝ)
    (hlim : Tendsto profile atTop (𝓝 L))
    (hlo : ∀ᶠ C in atTop, ∀ s, P s → profile C ≤ centeredProxyRisk C (K C) s) :
    ∀ᶠ C in atTop, ∀ s, P s → T ≤ finiteCalibrationResidualVariance C (K C) s := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  let δ := (L - T) / 4
  let η := δ / (|T| + 1)
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hη : 0 < η := div_pos hd (by positivity)
  have heq : η * (|T| + 1) = δ := by
    unfold η
    exact div_mul_cancel₀ _ (by positivity)
  have hηT : η * T ≤ δ := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self T) hη.le
    nlinarith
  have hL := Metric.tendsto_nhds.1 hlim δ hd
  have hB := Metric.tendsto_nhds.1 (apErrorBound_tendsto_zero hK hr)
    (δ / (1 + η⁻¹)) (by positivity)
  filter_upwards [hlo, hL, hB, hCK, eventually_ge_atTop (1 : ℕ),
    hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hlo hL hB hck hc hk
  intro s hs
  have hp := hlo s hs
  rw [Real.dist_eq] at hL
  rw [Real.dist_eq, sub_zero] at hB
  have hE := (lt_div_iff₀ (show 0 < 1 + η⁻¹ by positivity)).mp (abs_lt.mp hB).2
  have hf := (centeredProxyRisk_sandwich hc hk hck s η hη).2
  by_contra! ht
  have hmul := mul_lt_mul_of_pos_left ht (show 0 < 1 + η by positivity)
  have hd' : L - T = 4 * δ := by dsimp [δ]; ring
  nlinarith [(abs_lt.mp hL).1]

/-- The degree-independent finite floor converges to the canonical centered floor. -/
theorem centeredFiniteFloor_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C : ℕ => ((C : ℝ) / (K C : ℝ)) ^ 2 * centeredHitFloor C)
      atTop (𝓝 (centeredFloorRisk κ)) := by
  have hk : 0 < κ := by linarith
  have h := ((reciprocal_cutoff_ratio hk.ne' hr).pow 2).mul centeredHitFloor_tendsto
  have he : (1 / κ) ^ 2 * (1 / 180) = centeredFloorRisk κ := by
    unfold centeredFloorRisk
    ring
  rw [he] at h
  exact h

/-- Every strict lower threshold of the canonical floor holds uniformly eventually. -/
theorem proportional_centeredResidual_uniform_floor {K : ℕ → ℕ} {κ T : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hT : T < centeredFloorRisk κ) :
    ∀ᶠ C in atTop, ∀ s : ℝ, T ≤ finiteCalibrationResidualVariance C (K C) s := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have h := eventual_centeredResidual_lower hκ hr hT (fun _ => True) _
    (centeredFiniteFloor_tendsto hκ hr) (by
      filter_upwards [hCK, eventually_ge_atTop (1 : ℕ),
        hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hck hc hk
      intro s _
      exact centeredProxyRisk_finite_lower hc hk hck s)
  filter_upwards [h] with C hC
  intro s
  exact hC s trivial

/-- Uniform positive gap away from degree one, over all real degrees. -/
theorem proportional_centeredResidual_uniform_gap {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ C in atTop,
      ∀ s : ℝ, ε ≤ |s - 1| → centeredFloorRisk κ + δ ≤
        finiteCalibrationResidualVariance C (K C) s := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have hk0 : 0 < κ := by linarith
  let e := min ε (1 / 2)
  have he0 : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  let b := 1 / κ
  let a := κ ^ (1 - (1 - e))
  let v := (1 / realZeta (1 + e)) ^ 2 / 2
  have ha : 1 < a := Real.one_lt_rpow hκ (by linarith)
  have hb0 : 0 < b := one_div_pos.mpr hk0
  have hb1 : b ≤ 1 := (div_le_iff₀ hk0).mpr (by simpa using hκ.le)
  have hv : 0 < v := by
    have hz := realZeta_pos (show 1 < 1 + e by linarith)
    unfold v
    positivity
  have hc : 0 < b / 2 - b ^ 2 / 3 := by
    have hh := mul_le_mul_of_nonneg_left hb1 hb0.le
    nlinarith only [hh, hb0]
  let L₁ := centeredFloorRisk κ + b ^ 2 * (1 / 12) * (a - 1) ^ 2
  let L₂ := centeredFloorRisk κ + (b / 2 - b ^ 2 / 3) * v
  have h₁ : centeredFloorRisk κ < L₁ := by
    have hpos : 0 < b ^ 2 * (1 / 12) * (a - 1) ^ 2 := by
      have hh : 0 < a - 1 := sub_pos.mpr ha
      positivity
    dsimp only [L₁]
    linarith
  have h₂ : centeredFloorRisk κ < L₂ := by
    have hp := mul_pos hc hv
    dsimp only [L₂]
    linarith
  let δ := (min L₁ L₂ - centeredFloorRisk κ) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr (lt_min h₁ h₂)) (by norm_num)
  have ht₁ : centeredFloorRisk κ + δ < L₁ := by
    have hh := min_le_left L₁ L₂
    dsimp only [δ]
    linarith
  have ht₂ : centeredFloorRisk κ + δ < L₂ := by
    have hh := min_le_right L₁ L₂
    dsimp only [δ]
    linarith
  have hb := reciprocal_cutoff_ratio hk0.ne' hr
  have hA := normalizedTotal_fixed_limit hκ (show 0 ≤ 1 - e by linarith) hr
  rw [ite_eq_left (show 1 - e < 1 by linarith)] at hA
  have hfloor := centeredFiniteFloor_tendsto hκ hr
  have hm := ((hb.pow 2).mul centeredHitVariance_tendsto).mul
    ((hA.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
  have hlim₁ := hfloor.add hm
  obtain ⟨hm1, hm2, _, _⟩ := hitMoment_limits
  have hcoef := (hb.mul hm1).sub ((hb.pow 2).mul hm2)
  have hlim₂ := hfloor.add (hcoef.mul (tendsto_const_nhds (x := v)))
  have hbelow := eventual_centeredResidual_lower hκ hr ht₁ (fun s => s ≤ 1 - e) _
    (show Tendsto _ atTop (𝓝 L₁) from hlim₁) (by
      filter_upwards [hCK, eventually_ge_atTop (1 : ℕ),
        hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hck hcN hk
      intro s hs
      rw [centeredProxyRisk_finite_gap hcN hk hck]
      have ha0 := normalizedTotal_ge_one hcN hck (1 - e)
      have ha1 := normalizedTotal_antitone hcN hck hs
      have hsq : (normalizedTotal C (K C) (1 - e) - 1) ^ 2 ≤
          (normalizedTotal C (K C) s - 1) ^ 2 := by
        have hh := mul_nonneg (sub_nonneg.mpr ha1)
          (show 0 ≤ normalizedTotal C (K C) s + normalizedTotal C (K C) (1 - e) - 2 by linarith)
        nlinarith only [hh]
      have hp := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (sq_nonneg ((C : ℝ) / (K C : ℝ))) (centeredHitVariance_pos hcN).le)
      have hpop := mul_nonneg (centered_rankCoefficient_nonneg hck)
        (populationCorrection_nonneg (C := C) hk s)
      linarith only [hp, hpop])
  have hlarge := tendsto_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK)
    (2 * realZeta (1 + e) ^ 4)
  have habove := eventual_centeredResidual_lower hκ hr ht₂ (fun s => 1 + e ≤ s)
    (fun C : ℕ => ((C : ℝ) / (K C : ℝ)) ^ 2 * centeredHitFloor C +
      (((C : ℝ) / (K C : ℝ)) * hitMoment C 1 -
        ((C : ℝ) / (K C : ℝ)) ^ 2 * hitMoment C 2) * v)
    (by
      have heq : centeredFloorRisk κ +
          (1 / κ * (1 / 2) - (1 / κ) ^ 2 * (1 / 3)) * v = L₂ := by
        dsimp [L₂, b]
        ring
      rw [heq] at hlim₂
      exact hlim₂) (by
      filter_upwards [hCK, eventually_ge_atTop (1 : ℕ), hlarge,
        hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hck hcN hlarge hk
      intro s hs
      rw [centeredProxyRisk_finite_gap hcN hk hck]
      have hv' := populationCorrection_uniform_lower hcN hk (by linarith : 1 < 1 + e) hs hlarge
      have hp := mul_le_mul_of_nonneg_left hv' (centered_rankCoefficient_nonneg hck)
      have hm' := mul_nonneg
        (mul_nonneg (sq_nonneg ((C : ℝ) / (K C : ℝ))) (centeredHitVariance_pos hcN).le)
        (sq_nonneg (normalizedTotal C (K C) s - 1))
      change ((C : ℝ) / (K C : ℝ)) ^ 2 * centeredHitFloor C +
        (((C : ℝ) / (K C : ℝ)) * hitMoment C 1 -
          ((C : ℝ) / (K C : ℝ)) ^ 2 * hitMoment C 2) *
          ((1 / realZeta (1 + e)) ^ 2 / 2) ≤ _
      linarith only [hp, hm'])
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hbelow, habove] with C hlo hup
  intro s hs
  rcases le_abs.mp (heε.trans hs) with h | h
  · exact hup s (by linarith)
  · exact hlo s (by linarith)

end
end NRRGProportionalCutoff
