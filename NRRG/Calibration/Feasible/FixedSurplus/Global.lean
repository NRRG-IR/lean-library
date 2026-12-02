import NRRG.Calibration.Feasible.FixedSurplus.Risk

/-! Collection I — Phase III.5E: global fixed-surplus optimality. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

def feasibleSupercapacityFiniteFloor (C K : ℕ) : ℝ :=
  ((C : ℝ) / K)^2 * feasibleExactCapacityFiniteFloor C

theorem feasibleFullProxyMSE_ge_supercapacity_floor {C K : ℕ}
    (hc : 0 < C) (hk : 1 < K) (hck : C ≤ K) (s : ℝ) :
    feasibleSupercapacityFiniteFloor C K ≤ feasibleFullProxyMSE C K s := by
  have ha : 1 ≤ feasibleFullTotal C K s := by
    rcases eq_or_lt_of_le hck with h | h
    · subst K
      rw [feasibleFullTotal_exact_capacity hc]
    · exact (feasibleSupercapacityAmplitude_gt_one hc h s).le
  have h23 : hitMoment C 3 ≤ hitMoment C 2 := hitMoment_antitone C (by decide)
  have h12 : hitMoment C 2 ≤ hitMoment C 1 := hitMoment_antitone C (by decide)
  have hm := hitMoment_nonneg C 2
  let b : ℝ := (C : ℝ) / K
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]
    exact (div_le_one₀ (by positivity : 0 < (K : ℝ))).2 (by exact_mod_cast hck)
  have hcoef : 0 ≤ b * hitMoment C 1 - b^2 * hitMoment C 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hb1) hm
    have h' := mul_nonneg hb (sub_nonneg.mpr h12)
    have h'' := mul_nonneg hb h
    nlinarith only [h', h'']
  have hv := mul_nonneg hcoef (feasibleFullCorrection_nonneg (C := C) hk s)
  let a := feasibleFullTotal C K s
  have hbias : 0 ≤ a^2 * hitMoment C 2 - 2*a*hitMoment C 3 + hitMoment C 4 -
      feasibleExactCapacityFiniteFloor C := by
    have h := mul_nonneg (sq_nonneg (a-1)) hm
    have h' := mul_nonneg (sub_nonneg.mpr (show 1 ≤ a from ha)) (sub_nonneg.mpr h23)
    unfold feasibleExactCapacityFiniteFloor
    nlinarith only [h, h']
  have h := mul_nonneg (sq_nonneg b) hbias
  rw [feasibleFullProxyMSE_supercapacity_closed hc hk hck]
  change b^2 * feasibleExactCapacityFiniteFloor C ≤
    b^2 * (a^2 * hitMoment C 2 - 2*a*hitMoment C 3 + hitMoment C 4) +
      (b*hitMoment C 1 - b^2*hitMoment C 2)*feasibleFullCorrection C K s
  linarith only [h, hv]

theorem fixedSurplusInverseRatio_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => (C : ℝ) / ((C+d : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := (fixedSurplusCutoffRatio_tendsto d).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  rw [inv_one] at h
  apply h.congr'
  exact Eventually.of_forall fun C => inv_div _ _

theorem fixedSurplusFiniteFloor_tendsto (d : ℕ) :
    Tendsto (fun C => feasibleSupercapacityFiniteFloor C (C+d)) atTop (𝓝 (1/30 : ℝ)) := by
  simpa [feasibleSupercapacityFiniteFloor] using
    ((fixedSurplusInverseRatio_tendsto d).pow 2).mul feasibleExactCapacityFiniteFloor_tendsto

theorem fixedSurplusZeroRisk_tendsto (d : ℕ) :
    Tendsto (fun C => feasibleFullMSE C (C+d) 0) atTop (𝓝 (1/30 : ℝ)) := by
  have hpow (N : ℕ) : harmonic N 0 = (N : ℝ) := by
    rw [harmonic_eq_powerSum]
    simp [powerSum]
  have ha : Tendsto (fun C => feasibleFullTotal C (C+d) 0) atTop (𝓝 1) := by
    apply (fixedSurplusCutoffRatio_tendsto d).congr'
    exact Eventually.of_forall fun C => by
      change ((C + d : ℕ) : ℝ) / (C : ℝ) = feasibleFullTotal C (C + d) 0
      rw [feasibleFullTotal_eq, hpow, hpow]
  have hv : Tendsto (fun C => feasibleFullCorrection C (C+d) 0) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hc
    symm
    rw [feasibleFullCorrection, feasibleFullSquareMass_eq, feasibleFullTotal_eq, mul_zero, hpow,
        hpow]
    have hc0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    have hk0 : ((C+d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show C+d ≠ 0 by omega)
    have heq : ((↑(C + d) : ℝ) / (C : ℝ)^2) -
        (((↑(C + d) : ℝ) / (C : ℝ))^2 / (↑(C + d) : ℝ)) = 0 := by
      field_simp [hc0, hk0]; ring
    rw [heq, mul_zero]
  have hp := feasibleFullProxyMSE_supercapacity_boundary_limit (fixedSurplusShift_tendsto d)
    (Eventually.of_forall fun C => (by omega : C ≤ C+d)) (fixedSurplusInverseRatio_tendsto d) ha hv
  have he : (1/80 + (1-3/4)^2/3 + 0/6 : ℝ) = 1/30 := by norm_num
  rw [he] at hp
  exact feasibleFullMSE_tendsto_of_proxy_unified (fixedSurplusShift_tendsto d)
    (fixedSurplusCutoffRatio_tendsto d) (by norm_num) hp

theorem fixedSurplusMSE_eventually_ge_floor (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, ∀ s : ℝ, 1 / 30 - ε ≤ feasibleFullMSE C (C + d) s := by
  let L : ℝ := 1 / 30
  have hL : 0 ≤ L := by norm_num [L]
  let η : ℝ := ε / (2 * (L + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  have heq : η * (L + 1) = ε / 2 := by
    dsimp [η]
    field_simp [show L + 1 ≠ 0 by linarith]
  have hηL : η * L ≤ ε / 2 := by nlinarith only [heq, hη]
  have hgap : L - ε < L / (1 + η) := by
    apply (lt_div_iff₀ (show 0 < 1 + η by positivity)).mpr
    have hp : 0 ≤ ε * η := mul_nonneg hε.le hη.le
    calc
      (L - ε) * (1 + η) = L + η * L - ε - ε * η := by ring
      _ ≤ L + ε / 2 - ε - ε * η :=
        sub_le_sub_right (sub_le_sub_right (by
          simpa only [add_comm] using add_le_add_left hηL L) ε) (ε * η)
      _ ≤ L + ε / 2 - ε := sub_le_self _ hp
      _ = L - ε / 2 := by ring
      _ < L := sub_lt_self _ (by positivity)
  have hr := fixedSurplusCutoffRatio_tendsto d
  have hK := fixedSurplusShift_tendsto d
  have hb := apErrorBound_tendsto_zero hK hr
  have hf := fixedSurplusFiniteFloor_tendsto d
  have ht : Tendsto (fun C => (feasibleSupercapacityFiniteFloor C (C + d) -
      (1 + η⁻¹) * apErrorBound C (C + d)) / (1 + η)) atTop (𝓝 (L / (1 + η))) := by
    simpa only [mul_zero, sub_zero, L] using
      (hf.sub (hb.const_mul (1 + η⁻¹))).div_const (1 + η)
  filter_upwards [ht.eventually (lt_mem_nhds hgap),
    eventually_ge_atTop (2 : ℕ)] with C hl hc
  intro s
  have hk : 1 < C + d := by omega
  have hp := feasibleFullProxyMSE_ge_supercapacity_floor (C := C) (by omega) hk (by omega) s
  have hs := (feasibleFullMSE_proxy_sandwich_unified (show 0 < C by omega) hk s η hη).2
  have hh := (lt_div_iff₀ (show 0 < 1 + η by positivity)).mp hl
  change L - ε ≤ feasibleFullMSE C (C + d) s
  have hbound : feasibleSupercapacityFiniteFloor C (C + d) -
      (1 + η⁻¹) * apErrorBound C (C + d) ≤
      (1 + η) * feasibleFullMSE C (C + d) s := by
    apply (sub_le_iff_le_add).2
    exact hp.trans hs
  have hstrict : (L - ε) * (1 + η) <
      (1 + η) * feasibleFullMSE C (C + d) s := hh.trans_le hbound
  apply le_of_not_gt
  intro hbad
  have hbad' := mul_lt_mul_of_pos_left hbad (show 0 < 1 + η by positivity)
  rw [mul_comm (L - ε) (1 + η)] at hstrict
  exact (not_lt_of_ge hbad'.le) hstrict

theorem fixedSurplusOptimalRisk_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleOptimalRisk C (C + d)) atTop (𝓝 (1 / 30 : ℝ)) := by
  have hz := fixedSurplusZeroRisk_tendsto d
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hl := fixedSurplusMSE_eventually_ge_floor d (show 0 < ε / 2 by positivity)
  have hu := Metric.tendsto_nhds.1 hz ε hε
  filter_upwards [hl, hu] with C hl hu
  have hb : BddBelow (Set.range (feasibleFullMSE C (C + d))) :=
    ⟨0, fun x ⟨s, hs⟩ => by rw [← hs]; exact feasibleFullMSE_nonneg_global C (C + d) s⟩
  have hlo : 1 / 30 - ε / 2 ≤ feasibleOptimalRisk C (C + d) :=
    le_csInf ⟨_, ⟨0, rfl⟩⟩ (fun x ⟨s, hs⟩ => by rw [← hs]; exact hl s)
  have hhi : feasibleOptimalRisk C (C + d) ≤ feasibleFullMSE C (C + d) 0 :=
    csInf_le hb ⟨_, rfl⟩
  rw [Real.dist_eq] at hu ⊢
  have hh := (abs_lt.mp hu).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩


theorem fixedSurplusLinearDegree_not_optimal {p : ℕ → ℝ} {tau : ℝ}
    (ht : 0 < tau) (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    ¬ Tendsto (fun C => feasibleFullMSE C (C+d) (-p C) -
      feasibleOptimalRisk C (C+d)) atTop (𝓝 0) := by
  intro h
  have hl := (feasibleFixedSurplusRisk_tendsto ht hr d).sub (fixedSurplusOptimalRisk_tendsto d)
  have he := tendsto_nhds_unique hl h
  linarith [fixedSurplusRisk_gt_floor d ht]

end
end NRRGProportionalCutoff
