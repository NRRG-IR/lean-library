import NRRG.Calibration.Feasible.Risk.MSELimits

/-! Collection I — Phase II.4C: unconditional subcapacity MSE transfer. -/
open Filter
open scoped BigOperators Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleFullMSE_proxy_sandwich {C K : ℕ} (hC : 0 < C) (hk : 1 < K)
    (hKC : K ≤ C) (s η : ℝ) (hη : 0 < η) :
    feasibleFullMSE C K s ≤ (1 + η) * feasibleFullProxyMSE C K s + (1 + η⁻¹) * apErrorBound C K ∧
    feasibleFullProxyMSE C K s ≤ (1 + η) * feasibleFullMSE C K s + (1 + η⁻¹) * apErrorBound C K :=
        by
  have young (x y : ℝ) :
      (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 := by
    have h : 0 ≤ (η * x - y) ^ 2 * η⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hη.le)
    have he : (η * x - y) ^ 2 * η⁻¹ =
        (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 - (x + y) ^ 2 := by
      field_simp [hη.ne']
      ring
    linarith
  let F : Fin (K + 1) → Finset (Fin K) → ℝ := fun _ R => fullCapacityNRRG C s R - ap C R
  let G : Fin (K + 1) → Finset (Fin K) → ℝ :=
    fun m R => fullCapacityNRRG C s R - apProxy C K m.val
  have compare (U V : Fin (K + 1) → Finset (Fin K) → ℝ)
      (hp : ∀ m R, (U m R - V m R) ^ 2 = (ap C R - apProxy C K m.val) ^ 2) :
      (∑ m, maskMean K m.val (fun R => (U m R) ^ 2)) / ((K : ℝ) + 1) ≤
      (1 + η) * ((∑ m, maskMean K m.val (fun R => (V m R) ^ 2)) / ((K : ℝ) + 1)) +
        (1 + η⁻¹) * apErrorBound C K := by
    have ht (m : Fin (K + 1)) :
        maskMean K m.val (fun R => (U m R) ^ 2) ≤
        maskMean K m.val (fun R => (V m R) ^ 2) * (1 + η) +
          apErrorBound C K * (1 + η⁻¹) := by
      have ht := maskMean_mono (K := K) (m := m.val)
          (f := fun R => (U m R) ^ 2)
          (g := fun R => (V m R) ^ 2 * (1 + η) +
            (ap C R - apProxy C K m.val) ^ 2 * (1 + η⁻¹)) (fun R _ => by
        have h := young (V m R) (U m R - V m R)
        rw [show V m R + (U m R - V m R) = U m R by ring, hp] at h
        simpa only [mul_comm] using h)
      rw [maskMean_add, maskMean_mul_const, maskMean_mul_const] at ht
      apply ht.trans
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right
        (conditional_ap_proxy_bound hC hk (Nat.le_of_lt_succ m.isLt))
        (by positivity)
    have hn : 0 < (K : ℝ) + 1 := by positivity
    calc
      _ ≤ (∑ m : Fin (K + 1), (maskMean K m.val (fun R => (V m R) ^ 2) * (1 + η) +
          apErrorBound C K * (1 + η⁻¹))) / ((K : ℝ) + 1) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ht m) hn.le
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hn.ne']
  unfold feasibleFullMSE feasibleCalibrationMean feasibleFullProxyMSE
  rw [show feasibleHitCapacity C K = K from min_eq_right hKC]
  constructor
  · exact compare F G (fun m R => by dsimp [F, G]; ring)
  · exact compare G F (fun m R => by dsimp [F, G]; ring)

theorem feasibleFullMSE_tendsto_of_proxy {K : ℕ → ℕ} {s : ℕ → ℝ} {κ L : ℝ}
    (hK : Tendsto K atTop atTop) (hKC : ∀ᶠ C in atTop, K C ≤ C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hL : 0 ≤ L)
    (hproxy : Tendsto (fun C => feasibleFullProxyMSE C (K C) (s C)) atTop (𝓝 L)) :
    Tendsto (fun C => feasibleFullMSE C (K C) (s C)) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / (4 * (L + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  have heq : η * (L + 1) = ε / 4 := by
    dsimp [η]
    field_simp [show L + 1 ≠ 0 by linarith]
  have hηL : η * L ≤ ε / 4 := by nlinarith
  have hp := Metric.tendsto_nhds.1 hproxy (ε / (4 * (1 + η))) (by positivity)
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
    nlinarith [hf.2, hp'.1]
  · nlinarith [hf.1]

theorem feasibleFullMSE_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleFullMSE C (K C) s) atTop
      (𝓝 (feasibleSubcapacityRisk κ s)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  have hKC : ∀ᶠ C in atTop, K C ≤ C := by
    filter_upwards [hr.eventually (gt_mem_nhds hκ1), eventually_ge_atTop (1 : ℕ)] with C hc hp
    have hp' : (0 : ℝ) < C := by exact_mod_cast hp
    have hh : (K C : ℝ) < C := by
      have hh := (div_lt_iff₀ hp').mp hc
      simpa only [one_mul] using hh
    exact_mod_cast hh.le
  have hp := feasibleFullProxyMSE_fixed_limit (s := s) hκ hκ1 hr
  have hL : 0 ≤ feasibleSubcapacityRisk κ s := by
    apply ge_of_tendsto hp
    apply Filter.Eventually.of_forall
    intro C
    unfold feasibleFullProxyMSE maskMean
    positivity
  exact feasibleFullMSE_tendsto_of_proxy (s := fun _ => s) hK hKC hr hL hp

end
end NRRGProportionalCutoff
