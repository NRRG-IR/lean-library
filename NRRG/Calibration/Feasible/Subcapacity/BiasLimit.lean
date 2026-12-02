import NRRG.Calibration.Feasible.Subcapacity.MeasureTransfer

/-! Collection I — IV.10B.2B: actual first-moment convergence. -/
open Filter
open scoped BigOperators Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleFullNRRG_mean_subcapacity {C K : ℕ} (hKC : K ≤ C) (s : ℝ) :
    feasibleCalibrationMean C K (fullCapacityNRRG C s) =
      feasibleFullTotal C K s * hitMoment K 1 := by
  unfold feasibleCalibrationMean
  rw [show feasibleHitCapacity C K = K from min_eq_right hKC]
  have h (m : Fin (K+1)) :
      maskMean K m.val (fullCapacityNRRG C s) =
        feasibleFullTotal C K s * ((m.val : ℝ) / K) := by
    rw [show (fullCapacityNRRG C s : Finset (Fin K) → ℝ) =
      (fun R => ∑ r ∈ R, feasibleScoreWeight C s r) from
        funext (feasibleFullNRRG_eq_weighted C s)]
    rw [maskMean_weighted (Nat.le_of_lt_succ m.isLt)]
    exact mul_comm _ _
  unfold finiteCalibrationMean
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  unfold hitMoment
  simp only [pow_one]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem feasibleAP_mean_subcapacity_error {C K : ℕ} (hC : 0 < C)
    (hk : 1 < K) (hKC : K ≤ C) {ε : ℝ} (hε : 0 < ε)
    (he : apErrorBound C K < ε ^ 2) :
    |feasibleCalibrationMean C K (ap C) - ((K : ℝ)/C)*hitMoment K 2| ≤ ε := by
  let b := (K : ℝ)/C
  let t : Fin (K+1) → ℝ := fun m => (m.val : ℝ)/K
  have h (m : Fin (K+1)) :
      |maskMean K m.val (ap C) - b * t m ^ 2| ≤ ε := by
    have hm := Nat.le_of_lt_succ m.isLt
    have hc := maskMean_cauchy (K := K) (m := m.val)
      (fun R => ap C R - apProxy C K m.val) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, maskMean_const hm, maskMean_sub] at hc
    have hb := conditional_ap_proxy_bound hC hk hm
    change maskMean K m.val (fun R => (ap C R - apProxy C K m.val)^2) ≤ apErrorBound C K at hb
    have hp : apProxy C K m.val = b * t m ^ 2 := by
      unfold apProxy b t
      have hn : (K : ℝ) ≠ 0 := by positivity
      field_simp [hn]
    rw [hp] at hc hb
    have hs : (maskMean K m.val (ap C) - b * t m ^ 2)^2 < ε^2 :=
      lt_of_le_of_lt (hc.trans hb) he
    apply abs_le.mpr
    constructor
    · by_contra! hn
      nlinarith [mul_pos (show 0 < - (maskMean K m.val (ap C) - b * t m ^ 2) - ε by linarith)
          (show 0 < - (maskMean K m.val (ap C) - b * t m ^ 2) + ε by linarith)]
    · by_contra! hn
      nlinarith [mul_pos (show 0 < maskMean K m.val (ap C) - b * t m ^ 2 - ε by linarith)
          (show 0 < maskMean K m.val (ap C) - b * t m ^ 2 + ε by linarith)]
  unfold feasibleCalibrationMean
  rw [show feasibleHitCapacity C K = K from min_eq_right hKC]
  have hn : 0 < (K : ℝ)+1 := by positivity
  have hsum : (∑ m : Fin (K+1), b * t m ^ 2) = b * (∑ m : Fin (K+1), t m ^ 2) := by
    rw [Finset.mul_sum]
  have hconst : (∑ _m : Fin (K+1), ε) = ((K : ℝ)+1)*ε := by
    simp [nsmul_eq_mul, Nat.cast_add]
  change |(∑ m : Fin (K+1), maskMean K m.val (ap C))/((K : ℝ)+1) -
    b * ((∑ m : Fin (K+1), t m ^ 2)/((K : ℝ)+1))| ≤ ε
  rw [← mul_div_assoc, ← hsum, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ ∑ m : Fin (K+1), |maskMean K m.val (ap C) - b * t m ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin (K+1), ε := Finset.sum_le_sum fun m _ => h m
    _ = _ := by rw [hconst]; ring

theorem feasibleFullResidualBias_subcapacity_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullResidualBias C (K C) s) atTop
      (𝓝 (feasibleSubcapacityBias κ s)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ)] with C hc hp
    have hp' : (0 : ℝ) < C := by exact_mod_cast hp
    have hh : (K C : ℝ) < C := by
      simpa only [one_mul] using (div_lt_iff₀ hp').mp hc
    exact_mod_cast hh.le
  have ha : Tendsto (fun C => feasibleFullTotal C (K C) s) atTop (𝓝 (feasibleLimitTotal κ s)) := by
    simpa only [feasibleFullTotal_eq, feasibleLimitTotal] using
      (feasible_harmonic_ratio_limit (s := s) hκ hr)
  obtain ⟨h1,h2,_,_⟩ := hitMoment_limits
  have hn := (ha.mul (h1.comp hK)).congr' (show ∀ᶠ C in atTop,
      feasibleFullTotal C (K C) s * hitMoment (K C) 1 =
        feasibleCalibrationMean C (K C) (fullCapacityNRRG C s) from by
    filter_upwards [hKC] with C hc
    exact (feasibleFullNRRG_mean_subcapacity hc s).symm)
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
  have hh := hn.sub hap'
  have he : feasibleLimitTotal κ s * (1/2) - κ*(1/3) = feasibleSubcapacityBias κ s := by
    unfold feasibleSubcapacityBias
    ring
  rw [he] at hh
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun C => by
    unfold feasibleFullResidualBias feasibleCalibrationMean finiteCalibrationMean
    simp only [maskMean_sub, Finset.sum_sub_distrib, sub_div])

theorem feasibleFullResidualVariance_subcapacity_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullResidualVariance C (K C) s) atTop
      (𝓝 (feasibleSubcapacityCenteredRisk κ s)) :=
  feasibleFullResidualVariance_subcapacity_limit hκ hκ1 hr
    (feasibleFullResidualBias_subcapacity_fixed_limit hκ hκ1 hr)

end
end NRRGProportionalCutoff
