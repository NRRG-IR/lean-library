import NRRG.Calibration.Feasible.FixedDeficit.Bracketing

/-! Collection I — Phase III.4E.3B: risk separation and compact containment. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- A uniform actual-risk gap below 1/30 implies a uniform proxy-risk gap. -/
theorem fixedDeficitProxyGap {d : ℕ} {s : ℕ → ℝ} {r : ℝ}
    (hr : r < 1 / 30)
    (h : ∀ᶠ C in atTop, feasibleFullMSE C (C - d) (s C) ≤ r) :
    ∃ u : ℝ, u < 1 / 30 ∧
      ∀ᶠ C in atTop, feasibleFullProxyMSE C (C - d) (s C) ≤ u := by
  let η : ℝ := (1 / 30 - r) / (2 * (|r| + 1))
  have hη : 0 < η := div_pos (sub_pos.mpr hr) (by positivity)
  have he : η * (2 * (|r| + 1)) = 1 / 30 - r := by
    dsimp [η]
    field_simp [show (2 * (|r| + 1) : ℝ) ≠ 0 by positivity]
  have hg : (1 + η) * r < 1 / 30 := by
    have hm := mul_le_mul_of_nonneg_left (le_abs_self r) hη.le
    nlinarith only [he, hm, hη, hr]
  obtain ⟨u, hu, hu'⟩ := exists_between hg
  refine ⟨u, hu', ?_⟩
  have hratio := fixedDeficitCutoffRatio_tendsto d
  have hK := (feasible_cutoff_ratios (by norm_num : (0 : ℝ) < 1) hratio).2.2.1
  have hb := (apErrorBound_tendsto_zero hK hratio).const_mul (1 + η⁻¹)
  rw [mul_zero] at hb
  filter_upwards [h, hb.eventually (gt_mem_nhds (sub_pos.mpr hu)),
    eventually_ge_atTop (1 : ℕ), hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hc he hc' hk
  have hs := (feasibleFullMSE_proxy_sandwich (show 0 < C by omega)
    (show 1 < C - d by omega) (Nat.sub_le C d) (s C) η hη).2
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 + η by positivity)
  change (1 + η⁻¹) * apErrorBound C (C - d) < u - (1 + η) * r at he
  linarith only [hs, hm, he]

/-- A proxy-risk gap forces amplitude into a compact subinterval of (0,1). -/
theorem fixedDeficitAmplitudeGap {d : ℕ} {s : ℕ → ℝ} {u : ℝ}
    (hu : u < 1 / 30)
    (h : ∀ᶠ C in atTop, feasibleFullProxyMSE C (C - d) (s C) ≤ u) :
    ∃ L U : ℝ, 0 < L ∧ U < 1 ∧
      ∀ᶠ C in atTop, L ≤ feasibleFullTotal C (C - d) (s C) ∧
        feasibleFullTotal C (C - d) (s C) ≤ U := by
  have hr := fixedDeficitCutoffRatio_tendsto d
  have hK := (feasible_cutoff_ratios (by norm_num : (0 : ℝ) < 1) hr).2.2.1
  obtain ⟨_, h2, h3, _⟩ := hitMoment_limits
  have hm : Tendsto (fun C => hitMoment (C - d) 2) atTop (𝓝 (1 / 3 : ℝ)) := h2.comp hK
  have hn : Tendsto (fun C => ((↑(C - d) : ℝ) / C) * hitMoment (C - d) 3)
      atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [one_mul, Function.comp_apply] using hr.mul (h3.comp hK)
  have hf := feasibleFiniteRiskFloor_tendsto (by norm_num : (0 : ℝ) < 1) hr
  norm_num at hf
  have hg : Tendsto (fun C => hitMoment (C - d) 2 * (u - feasibleFiniteRiskFloor C (C - d)))
      atTop (𝓝 ((1 / 3 : ℝ) * (u - 1 / 80))) := hm.mul (tendsto_const_nhds.sub hf)
  let z : ℝ := (Real.sqrt (max 0 ((1 / 3 : ℝ) * (u - 1 / 80))) + 1 / 12) / 2
  have hs0 := Real.sqrt_nonneg (max 0 ((1 / 3 : ℝ) * (u - 1 / 80)))
  have hs2 := Real.sq_sqrt (le_max_left (0 : ℝ) ((1 / 3 : ℝ) * (u - 1 / 80)))
  have hmax : max 0 ((1 / 3 : ℝ) * (u - 1 / 80)) < (1 / 12 : ℝ)^2 := by
    apply max_lt <;> linarith
  have hslt : Real.sqrt (max 0 ((1 / 3 : ℝ) * (u - 1 / 80))) < 1 / 12 := by
    by_contra! hh
    have hp := mul_nonneg (show 0 ≤ Real.sqrt (max 0 ((1 / 3 : ℝ) * (u - 1 / 80))) - 1 / 12 by
        linarith)
      (show 0 ≤ Real.sqrt (max 0 ((1 / 3 : ℝ) * (u - 1 / 80))) + 1 / 12 by linarith)
    nlinarith only [hp, hs2, hmax]
  have hz : 0 < z := by dsimp [z]; linarith
  have hzlt : z < 1 / 12 := by dsimp [z]; linarith
  have hzg : (1 / 3 : ℝ) * (u - 1 / 80) < z^2 := by
    have hzs : Real.sqrt (max 0 ((1 / 3 : ℝ) * (u - 1 / 80))) < z := by dsimp [z]; linarith
    have hp := mul_pos (sub_pos.mpr hzs) (show 0 < z + Real.sqrt (max 0 ((1 / 3 : ℝ) * (u -
        1 / 80))) by linarith)
    nlinarith only [hp, hs2, le_max_right (0 : ℝ) ((1 / 3 : ℝ) * (u - 1 / 80))]
  let L : ℝ := 1 / 4 - z
  let U : ℝ := (1 + 3 * (1 / 4 + z)) / 2
  have hL : 0 < L := by dsimp [L]; linarith
  have hU : U < 1 := by dsimp [U]; linarith
  have hl : Tendsto (fun C => ((↑(C - d) : ℝ) / C) * hitMoment (C - d) 3 - hitMoment (C - d) 2 * L)
      atTop (𝓝 (1 / 4 - (1 / 3 : ℝ) * L)) := hn.sub (hm.mul_const L)
  have hh : Tendsto (fun C => hitMoment (C - d) 2 * U - ((↑(C - d) : ℝ) / C) * hitMoment (C - d) 3)
      atTop (𝓝 ((1 / 3 : ℝ) * U - 1 / 4)) := (hm.mul_const U).sub hn
  have hlz : z < 1 / 4 - (1 / 3 : ℝ) * L := by dsimp [L]; linarith
  have hhz : z < (1 / 3 : ℝ) * U - 1 / 4 := by dsimp [U]; linarith
  refine ⟨L, U, hL, hU, ?_⟩
  filter_upwards [h, hg.eventually (gt_mem_nhds hzg), hl.eventually (lt_mem_nhds hlz),
    hh.eventually (lt_mem_nhds hhz), hK.eventually (eventually_ge_atTop (2 : ℕ))]
        with C hp hg hl hh hk
  have hm0 := feasibleHitMoment_two_pos (show 0 < C - d by omega)
  have hv := feasibleFullCorrection_nonneg (C := C) (show 1 < C - d by omega) (s C)
  have hnon := mul_nonneg (mul_nonneg hm0.le (sub_nonneg.mpr (hitMoment_antitone (C - d)
      (by decide : 1 ≤ 2)))) hv
  have he := feasibleFullProxyMSE_completed_square (show 1 < C - d by omega) (Nat.sub_le C d) (s C)
  have hfloor : hitMoment (C - d) 2 * feasibleFiniteRiskFloor C (C - d) =
      ((↑(C - d) : ℝ) / C)^2 * (hitMoment (C - d) 2 * hitMoment (C - d) 4 - hitMoment (C -
          d) 3 ^ 2) := by
    unfold feasibleFiniteRiskFloor
    field_simp [hm0.ne']
  have hmul := mul_le_mul_of_nonneg_left hp hm0.le
  let D := hitMoment (C - d) 2 * feasibleFullTotal C (C - d) (s C) - ((↑(C - d) : ℝ) / C) *
      hitMoment (C - d) 3
  have hsq : D^2 < z^2 := by
    dsimp [D]
    nlinarith only [he, hfloor, hnon, hmul, hg]
  have hab : |D| < z := by
    apply abs_lt.mpr
    constructor <;> by_contra! hbad
    · have hprod := mul_nonneg (show 0 ≤ -D - z by linarith) (show 0 ≤ -D + z by linarith)
      nlinarith only [hprod, hsq]
    · have hprod := mul_nonneg (show 0 ≤ D - z by linarith) (show 0 ≤ D + z by linarith)
      nlinarith only [hprod, hsq]
  have hbounds := abs_lt.mp hab
  change z < ((↑(C - d) : ℝ) / C) * hitMoment (C - d) 3 - hitMoment (C - d) 2 * L at hl
  change z < hitMoment (C - d) 2 * U - ((↑(C - d) : ℝ) / C) * hitMoment (C - d) 3 at hh
  dsimp [D] at hbounds
  constructor
  · apply le_of_mul_le_mul_left _ hm0
    linarith only [hbounds.1, hl]
  · apply le_of_mul_le_mul_left _ hm0
    linarith only [hbounds.2, hh]

/-- Amplitude separation implies eventual compact containment of normalized power. -/
theorem fixedDeficitPower_compact_of_amplitude {d : ℕ} (hd : 1 ≤ d)
    {s : ℕ → ℝ} {L U : ℝ} (hL : 0 < L) (hU : U < 1)
    (h : ∀ᶠ C in atTop, L ≤ feasibleFullTotal C (C - d) (s C) ∧
      feasibleFullTotal C (C - d) (s C) ≤ U) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ᶠ C in atTop, a ≤ -s C / (C : ℝ) ∧ -s C / (C : ℝ) ≤ b := by
  let q := (max U 0 + 1) / 2
  let v := min L 1 / 2
  have hq0 : 0 < q := by dsimp [q]; have := le_max_right U (0 : ℝ); linarith
  have hq1 : q < 1 := by dsimp [q]; have := max_lt hU (by norm_num : (0 : ℝ) < 1); linarith
  have hUq : U < q := by dsimp [q]; have := le_max_left U (0 : ℝ); linarith
  have hv0 : 0 < v := div_pos (lt_min hL (by norm_num)) (by norm_num)
  have hv1 : v < 1 := by dsimp [v]; have := min_le_right L (1 : ℝ); linarith
  have hvL : v < L := by dsimp [v]; have := min_le_left L (1 : ℝ); linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a := -Real.log q / (d : ℝ)
  let c := -Real.log v / (d : ℝ)
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) hd0
  have hc : 0 < c := div_pos (neg_pos.mpr (Real.log_neg hv0 hv1)) hd0
  have heq : Real.exp (-((d : ℝ) * a)) = q := by
    have he : -((d : ℝ) * a) = Real.log q := by
      dsimp [a]; rw [mul_comm (d : ℝ), div_mul_cancel₀ _ hd0.ne', neg_neg]
    rw [he, Real.exp_log hq0]
  have hev : Real.exp (-((d : ℝ) * c)) = v := by
    have he : -((d : ℝ) * c) = Real.log v := by
      dsimp [c]; rw [mul_comm (d : ℝ), div_mul_cancel₀ _ hd0.ne', neg_neg]
    rw [he, Real.exp_log hv0]
  have hqa := fixedDeficitReferenceAmplitude_tendsto ha d
  have hvc := fixedDeficitReferenceAmplitude_tendsto hc d
  rw [heq] at hqa
  rw [hev] at hvc
  refine ⟨a, max c (a + 1), ha, lt_of_lt_of_le (by linarith) (le_max_right _ _), ?_⟩
  filter_upwards [h, hqa.eventually (lt_mem_nhds hUq), hvc.eventually (gt_mem_nhds hvL),
    eventually_ge_atTop (d + 1)] with C hC hqa hvc hcap
  constructor
  · by_contra! hn
    exact (not_lt_of_ge (fixedDeficitAmplitude_lower_bracket hd (by omega) hn.le |>.trans hC.2)) hqa
  · by_contra! hn
    have hc' : c ≤ -s C / (C : ℝ) := (le_max_left c (a + 1)).trans hn.le
    exact (not_lt_of_ge (hC.1.trans (fixedDeficitAmplitude_upper_bracket hd (by omega) hc'))) hvc

/-- Every sequence with a uniform strict risk gap is eventually interior and bounded. -/
theorem fixedDeficitPower_compact_of_risk {d : ℕ} (hd : 1 ≤ d)
    {s : ℕ → ℝ} {r : ℝ} (hr : r < 1 / 30)
    (h : ∀ᶠ C in atTop, feasibleFullMSE C (C - d) (s C) ≤ r) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ᶠ C in atTop, a ≤ -s C / (C : ℝ) ∧ -s C / (C : ℝ) ≤ b := by
  obtain ⟨u, hu, hp⟩ := fixedDeficitProxyGap hr h
  obtain ⟨L, U, hL, hU, hA⟩ := fixedDeficitAmplitudeGap hu hp
  exact fixedDeficitPower_compact_of_amplitude hd hL hU hA

end
end NRRGProportionalCutoff
