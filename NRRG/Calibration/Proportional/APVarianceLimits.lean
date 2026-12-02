import NRRG.Calibration.Proportional.ResidualVarianceLimits

/-! Proportional AP reference moments via the deterministic hit-count proxy. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Second moment of the deterministic AP proxy under the same hit-count law. -/
def calibrationAPProxySecondMoment (C K : ℕ) : ℝ :=
  (∑ m : Fin (C + 1), maskMean K m.val
    (fun _ => (apProxy C K m.val) ^ 2)) / ((C : ℝ) + 1)

theorem calibrationAPSecondMoment_proxy_sandwich {C K : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) (η : ℝ) (hη : 0 < η) :
    benchmarkAPSecondMoment C K ≤ (1 + η) * calibrationAPProxySecondMoment C K +
      (1 + η⁻¹) * apErrorBound C K ∧
    calibrationAPProxySecondMoment C K ≤ (1 + η) * benchmarkAPSecondMoment C K +
      (1 + η⁻¹) * apErrorBound C K := by
  have young (x y : ℝ) :
      (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 := by
    have h : 0 ≤ (η * x - y) ^ 2 * η⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hη.le)
    have he : (η * x - y) ^ 2 * η⁻¹ =
        (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 - (x + y) ^ 2 := by
      field_simp [hη.ne']
      ring
    linarith
  let F : Fin (C + 1) → Finset (Fin K) → ℝ := fun _ R => ap C R
  let G : Fin (C + 1) → Finset (Fin K) → ℝ :=
    fun m _ => apProxy C K m.val
  have compare (U V : Fin (C + 1) → Finset (Fin K) → ℝ)
      (hp : ∀ m R, (U m R - V m R) ^ 2 = (ap C R - apProxy C K m.val) ^ 2) :
      (∑ m, maskMean K m.val (fun R => (U m R) ^ 2)) / ((C : ℝ) + 1) ≤
      (1 + η) * ((∑ m, maskMean K m.val (fun R => (V m R) ^ 2)) / ((C : ℝ) + 1)) +
        (1 + η⁻¹) * apErrorBound C K := by
    have ht (m : Fin (C + 1)) :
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
        (conditional_ap_proxy_bound hC hk ((Nat.le_of_lt_succ m.isLt).trans hCK))
        (by positivity)
    have hn : 0 < (C : ℝ) + 1 := by positivity
    calc
      _ ≤ (∑ m : Fin (C + 1), (maskMean K m.val (fun R => (V m R) ^ 2) * (1 + η) +
          apErrorBound C K * (1 + η⁻¹))) / ((C : ℝ) + 1) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ht m) hn.le
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hn.ne']
  unfold benchmarkAPSecondMoment calibrationAPProxySecondMoment
  constructor
  · exact compare F G (fun m R => by dsimp [F, G])
  · exact compare G F (fun m R => by dsimp [F, G]; ring)


theorem calibrationAPProxySecondMoment_closed {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) :
    calibrationAPProxySecondMoment C K = ((C : ℝ) / K) ^ 2 * hitMoment C 4 := by
  have hc : (C : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  unfold calibrationAPProxySecondMoment hitMoment
  calc
    _ = (∑ m : Fin (C + 1), ((C : ℝ) / K) ^ 2 * ((m.val : ℝ) / C) ^ 4) /
        ((C : ℝ) + 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [maskMean_const ((Nat.le_of_lt_succ m.isLt).trans hCK)]
      unfold apProxy
      field_simp [hc, hk]
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem proportional_calibration_APProxySecondMoment_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => calibrationAPProxySecondMoment C (K C)) atTop
      (𝓝 (1 / (5 * κ ^ 2))) := by
  obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
  have h := ((reciprocal_cutoff_ratio (show κ ≠ 0 by linarith) hr).pow 2).mul
    hitMoment_limits.2.2.2
  have he : (1 / κ) ^ 2 * (1 / 5) = 1 / (5 * κ ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hCK, eventually_ge_atTop (1 : ℕ)] with C hc hC
  exact (calibrationAPProxySecondMoment_closed hC hc).symm

theorem calibrationAPSecondMoment_tendsto_of_proxy {K : ℕ → ℕ} {κ L : ℝ}
    (hK : Tendsto K atTop atTop) (hCK : ∀ᶠ C in atTop, C ≤ K C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hL : 0 ≤ L)
    (hproxy : Tendsto (fun C => calibrationAPProxySecondMoment C (K C)) atTop (𝓝 L)) :
    Tendsto (fun C => benchmarkAPSecondMoment C (K C)) atTop (𝓝 L) := by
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
  filter_upwards [hp, hb, hCK, eventually_ge_atTop (1 : ℕ),
    hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hp hb hck hc hk
  rw [Real.dist_eq, sub_zero] at hb
  rw [Real.dist_eq] at hp ⊢
  have hp' := abs_lt.mp hp
  have hf := calibrationAPSecondMoment_proxy_sandwich hc hk hck η hη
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


theorem proportional_calibration_APSecondMoment_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => benchmarkAPSecondMoment C (K C)) atTop
      (𝓝 (1 / (5 * κ ^ 2))) := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  exact calibrationAPSecondMoment_tendsto_of_proxy hK hCK hr (by positivity)
    (proportional_calibration_APProxySecondMoment_tendsto hκ hr)

theorem proportional_calibration_APVariance_tendsto {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => finiteCalibrationAPVariance C (K C)) atTop
      (𝓝 (4 / (45 * κ ^ 2))) := by
  obtain ⟨hCK, _⟩ := eventual_cutoff hκ hr
  have h := (proportional_calibration_APSecondMoment_tendsto hκ hr).sub
    ((proportional_calibration_APMean_tendsto hκ hr).pow 2)
  have he : 1 / (5 * κ ^ 2) - (1 / (3 * κ)) ^ 2 = 4 / (45 * κ ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [hCK] with C hc
  exact (finiteCalibrationAPVariance_exact hc).symm

end
end NRRGProportionalCutoff
