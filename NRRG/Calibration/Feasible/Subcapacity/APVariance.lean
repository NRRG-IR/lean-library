import NRRG.Calibration.Feasible.Subcapacity.BiasLimit

/-! Collection I — IV.10B.2C: actual AP variance and reduction limits. -/
open Filter
open scoped BigOperators Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleAP_mean_subcapacity_limit {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleCalibrationMean C (K C) (ap C)) atTop (𝓝 (κ/3)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ)] with C hc hp
    have hp' : (0 : ℝ) < C := by exact_mod_cast hp
    have hh : (K C : ℝ) < C := by
      simpa only [one_mul] using (div_lt_iff₀ hp').mp hc
    exact_mod_cast hh.le
  obtain ⟨_,h2,_,_⟩ := hitMoment_limits
  have herr : Tendsto (fun C => feasibleCalibrationMean C (K C) (ap C) -
      ((K C : ℝ)/C)*hitMoment (K C) 2) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hb := Metric.tendsto_nhds.1 (apErrorBound_tendsto_zero hK hr) ((ε/2)^2) (by positivity)
    filter_upwards [hb,hKC,eventually_ge_atTop (1 : ℕ),hK.eventually (eventually_ge_atTop (2 : ℕ))]
        with C hb hc hp hk
    rw [Real.dist_eq, sub_zero] at hb ⊢
    exact lt_of_le_of_lt (feasibleAP_mean_subcapacity_error (by omega) (by omega) hc
      (show 0 < ε/2 by positivity) (lt_of_le_of_lt (le_abs_self _) hb)) (by linarith)
  have hap := herr.add (hr.mul (h2.comp hK))
  have hap' : Tendsto (fun C => feasibleCalibrationMean C (K C) (ap C)) atTop (𝓝 (κ*(1/3))) := by
    rw [zero_add] at hap
    apply hap.congr'
    exact Filter.Eventually.of_forall (fun C => by
      simp only [Function.comp_apply]
      ring)
  have he : κ*(1/3) = κ/3 := by ring
  rw [he] at hap'
  exact hap'

theorem feasibleAP_secondMoment_subcapacity_error {C K : ℕ} (hC : 0 < C)
    (hk : 1 < K) (hKC : K ≤ C) {ε : ℝ} (hε : 0 < ε)
    (he : apErrorBound C K < ε ^ 2) :
    |feasibleCalibrationMean C K (fun R => ap C R ^ 2) -
      ((K : ℝ)/C)^2 * hitMoment K 4| ≤ ε^2 + 2*ε := by
  let b := (K : ℝ)/C
  let t : Fin (K+1) → ℝ := fun m => (m.val : ℝ)/K
  have h (m : Fin (K+1)) :
      |maskMean K m.val (fun R => ap C R ^ 2) - b^2 * t m ^ 4| ≤ ε^2 + 2*ε := by
    have hm := Nat.le_of_lt_succ m.isLt
    let q := apProxy C K m.val
    let f : Finset (Fin K) → ℝ := fun R => ap C R - q
    have hb : maskMean K m.val (fun R => f R ^ 2) ≤ apErrorBound C K :=
      conditional_ap_proxy_bound hC hk hm
    have hc := maskMean_cauchy (K := K) (m := m.val) f (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, maskMean_const hm] at hc
    have hs : (maskMean K m.val f)^2 < ε^2 := lt_of_le_of_lt (hc.trans hb) he
    have hf : |maskMean K m.val f| ≤ ε := by
      apply abs_le.mpr
      constructor
      · by_contra! hn
        nlinarith [mul_pos (show 0 < -maskMean K m.val f - ε by linarith)
          (show 0 < -maskMean K m.val f + ε by linarith)]
      · by_contra! hn
        nlinarith [mul_pos (show 0 < maskMean K m.val f - ε by linarith)
          (show 0 < maskMean K m.val f + ε by linarith)]
    have hq0 : 0 ≤ q := by unfold q apProxy; positivity
    have hq1 : q ≤ 1 := by
      have hmk : (m.val : ℝ) ≤ K := by exact_mod_cast hm
      have hmc : (m.val : ℝ) ≤ C := by exact_mod_cast (hm.trans hKC)
      have hk' : (0 : ℝ) < K := by positivity
      have hc' : (0 : ℝ) < C := by positivity
      unfold q apProxy
      have h1 : (m.val : ℝ)/K ≤ 1 := (div_le_iff₀ hk').2 (by simpa using hmk)
      have h2 : (m.val : ℝ)/C ≤ 1 := (div_le_iff₀ hc').2 (by simpa using hmc)
      calc
        _ ≤ (1 : ℝ)*1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 1 := one_mul _
    have hnon : 0 ≤ maskMean K m.val (fun R => f R ^ 2) := by
      unfold maskMean
      positivity
    have hex : maskMean K m.val (fun R => ap C R ^ 2) - q^2 =
        maskMean K m.val (fun R => f R ^ 2) + maskMean K m.val f * (2*q) := by
      have hh : (fun R : Finset (Fin K) => ap C R ^ 2) =
          (fun R => (f R ^ 2 + f R * (2*q)) + q^2) := by
        funext R
        dsimp [f]
        ring
      rw [hh, maskMean_add, maskMean_add, maskMean_mul_const, maskMean_const hm]
      ring
    have hq : q = b * t m ^ 2 := by
      unfold q apProxy b t
      have hn : (K : ℝ) ≠ 0 := by positivity
      field_simp [hn]
    rw [show b^2 * t m ^ 4 = q^2 by rw [hq]; ring, hex]
    calc
      _ ≤ |maskMean K m.val (fun R => f R ^ 2)| + |maskMean K m.val f * (2*q)| := abs_add_le _ _
      _ ≤ ε^2 + 2*ε := by
        rw [abs_of_nonneg hnon, abs_mul, abs_of_nonneg (show 0 ≤ 2*q by positivity)]
        have hh := mul_le_mul hf (show 2*q ≤ 2 by linarith) (by positivity) hε.le
        linarith
  unfold feasibleCalibrationMean
  rw [show feasibleHitCapacity C K = K from min_eq_right hKC]
  have hn : 0 < (K : ℝ)+1 := by positivity
  have hsum : (∑ m : Fin (K+1), b^2 * t m ^ 4) = b^2 * (∑ m : Fin (K+1), t m ^ 4) := by
    rw [Finset.mul_sum]
  have hconst : (∑ _m : Fin (K+1), (ε^2+2*ε)) = ((K : ℝ)+1)*(ε^2+2*ε) := by
    simp [nsmul_eq_mul, Nat.cast_add]
    ring
  change |(∑ m : Fin (K+1), maskMean K m.val (fun R => ap C R ^ 2))/((K : ℝ)+1) -
    b^2 * ((∑ m : Fin (K+1), t m ^ 4)/((K : ℝ)+1))| ≤ ε^2+2*ε
  rw [← mul_div_assoc, ← hsum, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ ∑ m : Fin (K+1), |maskMean K m.val (fun R => ap C R ^ 2) - b^2*t m ^ 4| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin (K+1), (ε^2+2*ε) := Finset.sum_le_sum fun m _ => h m
    _ = _ := by rw [hconst]; ring

theorem feasibleAP_secondMoment_subcapacity_limit {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleCalibrationMean C (K C) (fun R => ap C R ^ 2)) atTop (𝓝 (κ^2/5)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ)] with C hc hp
    have hp' : (0 : ℝ) < C := by exact_mod_cast hp
    have hh : (K C : ℝ) < C := by
      simpa only [one_mul] using (div_lt_iff₀ hp').mp hc
    exact_mod_cast hh.le
  obtain ⟨_,_,_,h4⟩ := hitMoment_limits
  have herr : Tendsto (fun C => feasibleCalibrationMean C (K C) (fun R => ap C R ^ 2) -
      ((K C : ℝ)/C)^2 * hitMoment (K C) 4) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := min 1 (ε/4)
    have hd : 0 < δ := lt_min (by norm_num) (by positivity)
    have hd1 : δ ≤ 1 := min_le_left _ _
    have hd2 : δ ≤ ε/4 := min_le_right _ _
    have hb := Metric.tendsto_nhds.1 (apErrorBound_tendsto_zero hK hr) (δ^2) (by positivity)
    filter_upwards [hb,hKC,eventually_ge_atTop (1 : ℕ),hK.eventually (eventually_ge_atTop (2 : ℕ))]
        with C hb hc hp hk
    rw [Real.dist_eq, sub_zero] at hb ⊢
    apply lt_of_le_of_lt (feasibleAP_secondMoment_subcapacity_error (by omega) (by omega) hc hd
      (lt_of_le_of_lt (le_abs_self _) hb))
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hh := herr.add ((hr.pow 2).mul (h4.comp hK))
  have he : (0 : ℝ) + κ^2*(1/5) = κ^2/5 := by ring
  rw [he] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun C => by
    simp only [Function.comp_apply]
    ring)

theorem feasibleFullAPVariance_subcapacity_fixed_limit {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullAPVariance C (K C)) atTop (𝓝 (feasibleSubcapacityAPVariance κ)) :=
        by
  have hh := (feasibleAP_secondMoment_subcapacity_limit hκ hκ1 hr).sub
    ((feasibleAP_mean_subcapacity_limit hκ hκ1 hr).pow 2)
  have he : κ^2/5 - (κ/3)^2 = feasibleSubcapacityAPVariance κ := by
    unfold feasibleSubcapacityAPVariance
    ring
  rw [he] at hh
  exact hh

theorem feasibleFullV0_subcapacity_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullV0 C (K C) s) atTop (𝓝 (feasibleSubcapacityV0 κ s)) :=
  feasibleFullV0_subcapacity_limit hκ (feasibleFullResidualVariance_subcapacity_fixed_limit hκ hκ1
      hr)
    (feasibleFullResidualVariance_subcapacity_fixed_limit hκ hκ1 hr)

theorem feasibleFullR2_subcapacity_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullR2 C (K C) s) atTop (𝓝 (feasibleSubcapacityR2 κ s)) :=
  feasibleFullR2_subcapacity_limit hκ hκ1 hr
      (feasibleFullAPVariance_subcapacity_fixed_limit hκ hκ1 hr)

theorem feasibleFullEV_subcapacity_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullEV C (K C) s) atTop (𝓝 (feasibleSubcapacityEV κ s)) :=
  feasibleFullEV_subcapacity_limit hκ (feasibleFullResidualVariance_subcapacity_fixed_limit hκ hκ1
      hr)
    (feasibleFullAPVariance_subcapacity_fixed_limit hκ hκ1 hr)

end
end NRRGProportionalCutoff
