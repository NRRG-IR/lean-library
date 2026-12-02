import NRRG.Calibration.Feasible.Uniform.AmplitudeMonotonicity

-- Revision 3: explicit capacity and pointwise moment limits.

/-! Collection I — Phase II.6C: uniform subcapacity risk lower bounds. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Degree-independent finite proxy approximation floor. -/
def feasibleFiniteRiskFloor (C K : ℕ) : ℝ :=
  ((K : ℝ) / C)^2 * (hitMoment K 4 - hitMoment K 3 ^ 2 / hitMoment K 2)

/-- The second hit moment is positive at every positive cutoff. -/
theorem feasibleHitMoment_two_pos {K : ℕ} (hK : 0 < K) :
    0 < hitMoment K 2 := by
  rw [(hitMoment_formulas hK).2.1]
  positivity

/-- The finite approximation floor bounds every reciprocal degree. -/
theorem feasibleFullProxyMSE_ge_floor {C K : ℕ}
    (hk : 1 < K) (hKC : K ≤ C) (s : ℝ) :
    feasibleFiniteRiskFloor C K ≤ feasibleFullProxyMSE C K s := by
  have hm := feasibleHitMoment_two_pos (show 0 < K by omega)
  have hd : hitMoment K 2 ≤ hitMoment K 1 := hitMoment_antitone K (by decide)
  have hv : 0 ≤ feasibleFullCorrection C K s :=
    feasibleFullCorrection_nonneg (C := C) hk s
  have hp : 0 ≤ hitMoment K 2 * (hitMoment K 1 - hitMoment K 2) *
      feasibleFullCorrection C K s :=
    mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hd)) hv
  have he := feasibleFullProxyMSE_completed_square hk hKC s
  have hf : hitMoment K 2 * feasibleFiniteRiskFloor C K =
      ((K : ℝ) / C)^2 * (hitMoment K 2 * hitMoment K 4 - hitMoment K 3 ^ 2) := by
    unfold feasibleFiniteRiskFloor
    field_simp [hm.ne']
  apply le_of_mul_le_mul_left _ hm
  rw [hf, he]
  linarith only [hp, sq_nonneg (hitMoment K 2 * feasibleFullTotal C K s -
    ((K : ℝ) / C) * hitMoment K 3)]

/-- The finite approximation floor converges to the canonical risk. -/
theorem feasibleFiniteRiskFloor_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFiniteRiskFloor C (K C)) atTop (𝓝 (κ^2 / 80)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  obtain ⟨_, h2, h3, h4⟩ := hitMoment_limits
  have h2K : Tendsto (fun C => hitMoment (K C) 2) atTop (𝓝 (1 / 3 : ℝ)) :=
    h2.comp hK
  have h3K : Tendsto (fun C => hitMoment (K C) 3) atTop (𝓝 (1 / 4 : ℝ)) :=
    h3.comp hK
  have h4K : Tendsto (fun C => hitMoment (K C) 4) atTop (𝓝 (1 / 5 : ℝ)) :=
    h4.comp hK
  have hquot : Tendsto (fun C => hitMoment (K C) 3 ^ 2 / hitMoment (K C) 2)
      atTop (𝓝 ((1 / 4 : ℝ)^2 / (1 / 3))) :=
    (h3K.pow 2).div h2K (by norm_num)
  have h := (hr.pow 2).mul (h4K.sub hquot)
  have he : κ^2 * ((1 / 5 : ℝ) - (1 / 4)^2 / (1 / 3)) = κ^2 / 80 := by ring
  rw [he] at h
  exact h

/-- Uniform eventual lower bound for the actual AP approximation risk.
The eventual cutoff is independent of the reciprocal degree. -/
theorem feasibleFullMSE_eventually_ge_canonical_floor {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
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
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ)] with C hc hp
    have hp' : (0 : ℝ) < C := by exact_mod_cast hp
    have hh : (K C : ℝ) < C := by
      simpa only [one_mul] using (div_lt_iff₀ hp').mp hc
    exact_mod_cast hh.le
  filter_upwards [ht.eventually (lt_mem_nhds hgap), hKC,
    eventually_ge_atTop (1 : ℕ), hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hl hc hC hk
  intro s
  have hp := feasibleFullProxyMSE_ge_floor hk hc s
  have hs := (feasibleFullMSE_proxy_sandwich hC hk hc s η hη).2
  have hh := (lt_div_iff₀ (show 0 < 1 + η by positivity)).mp hl
  change L - ε ≤ feasibleFullMSE C (K C) s
  apply le_of_mul_le_mul_left _ (show 0 < 1 + η by positivity)
  nlinarith only [hh, hp, hs]

end
end NRRGProportionalCutoff
