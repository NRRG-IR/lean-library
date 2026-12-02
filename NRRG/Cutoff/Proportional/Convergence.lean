module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public import NRRG.Cutoff.Proportional.Core
public import NRRG.Cutoff.Proportional.Moments
public import NRRG.Cutoff.Proportional.Reduction.Risk
public import NRRG.Cutoff.Proportional.Variance
public import NRRG.Foundations.HitSet.Core
public import NRRG.Harmonic.PowerSums
public import NRRG.Harmonic.Subcritical.Core

/-!
# Proportional cutoff convergence

Finite proxy-risk bounds, asymptotic risk limits,
uniform separation, and optimizer convergence.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff
noncomputable section

theorem maskMean_const {K m : ℕ} (hm : m ≤ K) (b : ℝ) :
    maskMean K m (fun _ => b) = b := by
  have hn : (K.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  simp [maskMean, masks, Finset.card_powersetCard, hn]

theorem maskMean_mono {K m : ℕ} {f g : Finset (Fin K) → ℝ}
    (h : ∀ R ∈ masks K m, f R ≤ g R) :
    maskMean K m f ≤ maskMean K m g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem maskMean_sub {K m : ℕ} (f g : Finset (Fin K) → ℝ) :
    maskMean K m (fun R => f R - g R) = maskMean K m f - maskMean K m g := by
  simp only [maskMean, Finset.sum_sub_distrib, sub_div]

theorem maskMean_add {K m : ℕ} (f g : Finset (Fin K) → ℝ) :
    maskMean K m (fun R => f R + g R) = maskMean K m f + maskMean K m g := by
  simp only [maskMean, Finset.sum_add_distrib, add_div]

@[expose] def prefixWeight {K : ℕ} (r t : Fin K) : ℝ := if t ≤ r then 1 else 0

theorem prefixWeight_total {K : ℕ} (r : Fin K) :
    ∑ t, prefixWeight r t = rank r := by
  classical
  rw [show (∑ t, prefixWeight r t) =
      ∑ t ∈ (Finset.Iic r), (1 : ℝ) by
        unfold prefixWeight
        rw [← Finset.sum_filter]
        congr 1
        ext t
        simp]
  simp [Fin.card_Iic, rank]

theorem prefixWeight_hits {K : ℕ} (r : Fin K) (R : Finset (Fin K)) :
    ∑ t ∈ R, prefixWeight r t = ((R.filter fun t => t ≤ r).card : ℝ) := by
  classical
  simp [prefixWeight]

@[expose] def prefixError {K : ℕ} (m : ℕ) (r : Fin K) (R : Finset (Fin K)) : ℝ :=
  (∑ t ∈ R, prefixWeight r t) - ((m : ℝ) / K) * rank r

theorem prefixError_secondMoment {K m : ℕ} (hk : 1 < K) (hm : m ≤ K) (r : Fin K) :
    maskMean K m (fun R => prefixError m r R ^ 2) ≤ 2 * rank r := by
  have he := maskMean_weighted hm (prefixWeight r)
  rw [prefixWeight_total] at he
  let p : ℝ := (m : ℝ) / K
  let w := prefixWeight r
  have hv := maskMean_weighted_variance_closed hk hm w
  have hsum : ∑ t, w t = rank r := prefixWeight_total r
  have hsq : (∑ t, w t ^ 2) = rank r := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [w, prefixWeight]
    split <;> simp
  have hcenter : maskMean K m (fun R => prefixError m r R ^ 2) =
      maskMean K m (fun R => (∑ t ∈ R, w t) ^ 2) - (p * rank r) ^ 2 := by
    unfold prefixError
    change maskMean K m (fun R => ((∑ t ∈ R, w t) - p * rank r) ^ 2) = _
    rw [show (fun R => ((∑ t ∈ R, w t) - p * rank r) ^ 2) =
      (fun R => ((∑ t ∈ R, w t) ^ 2 - (∑ t ∈ R, w t) * (2 * (p * rank r))) +
        (p * rank r) ^ 2) by funext R; ring]
    rw [maskMean_add, maskMean_sub, maskMean_mul_const, maskMean_const hm, he]
    change _ - (p * rank r) * _ + _ = _
    ring
  rw [hcenter]
  rw [hsq, hsum] at hv
  rw [hv]
  have hkR : (1 : ℝ) < K := by exact_mod_cast hk
  have hk2 : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_iff₀ (by linarith : (0 : ℝ) < K)).mpr (by
    simpa using (show (m : ℝ) ≤ K by exact_mod_cast hm))
  have hf : (K : ℝ) / ((K : ℝ) - 1) ≤ 2 :=
    (div_le_iff₀ (by linarith : 0 < (K : ℝ) - 1)).mpr (by linarith)
  have hf0 : 0 ≤ (K : ℝ) / ((K : ℝ) - 1) := by positivity
  change p * (1 - p) * _ * _ ≤ _
  have hpp : p * (1 - p) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp1 (sub_nonneg.mpr hp1)).trans (by linarith)
  calc
    _ ≤ p * (1 - p) * ((K : ℝ) / ((K : ℝ) - 1)) * rank r :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ 2 * rank r :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hpp hf0).trans (by simpa using hf))
        (by unfold rank; positivity)

#print axioms prefixError_secondMoment
end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

/-- The deterministic AP proxy when the hit count is fixed. -/
@[expose] def apProxy (C K m : ℕ) : ℝ := ((m : ℝ) / K) * ((m : ℝ) / C)

theorem conditional_ap_proxy_bound {C K m : ℕ} (hC : 0 < C)
    (hk : 1 < K) (hm : m ≤ K) :
    maskMean K m (fun R => (ap C R - apProxy C K m) ^ 2) ≤
      ((∑ r : Fin K, 1 / rank r) / (C : ℝ) ^ 2) * (2 * K) := by
  classical
  let H : ℝ := ∑ r : Fin K, 1 / rank r
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  have hr (r : Fin K) : 0 < rank r := by unfold rank; positivity
  have hH : 0 ≤ H := Finset.sum_nonneg fun r _ => one_div_nonneg.mpr (hr r).le
  have pointwise (R : Finset (Fin K)) (hR : R ∈ masks K m) :
      (ap C R - apProxy C K m) ^ 2 ≤
        (∑ r : Fin K, prefixError m r R ^ 2 / rank r) * (H / (C : ℝ) ^ 2) := by
    have hcard : R.card = m := (Finset.mem_powersetCard.mp hR).2
    have hd : ap C R - apProxy C K m =
        (∑ r ∈ R, prefixError m r R / rank r) / C := by
      unfold ap apProxy prefixError
      simp only [prefixWeight_hits, sub_div, mul_div_cancel_right₀ _ (hr _).ne',
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul R
      (f := fun r => 1 / rank r) (g := fun r => prefixError m r R ^ 2 / rank r)
      (r := fun r => prefixError m r R / rank r)
      (fun r _ => one_div_nonneg.mpr (hr r).le)
      (fun r _ => div_nonneg (sq_nonneg _) (hr r).le)
      (fun r _ => le_of_eq (by rw [div_pow]; ring))
    have hsum : (∑ r ∈ R, 1 / rank r) ≤ H :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
        (fun r _ _ => one_div_nonneg.mpr (hr r).le)
    have hsum' : (∑ r ∈ R, prefixError m r R ^ 2 / rank r) ≤
        ∑ r : Fin K, prefixError m r R ^ 2 / rank r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
        (fun r _ _ => div_nonneg (sq_nonneg _) (hr r).le)
    rw [hd, div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
    calc
      _ ≤ (∑ r ∈ R, 1 / rank r) * ∑ r ∈ R, prefixError m r R ^ 2 / rank r := hcs
      _ ≤ H * ∑ r : Fin K, prefixError m r R ^ 2 / rank r :=
        mul_le_mul hsum hsum' (Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (hr r).le) hH
      _ = _ := by field_simp
  apply (maskMean_mono pointwise).trans
  rw [maskMean_mul_const, maskMean_sum]
  calc
    _ ≤ (∑ _ : Fin K, (2 : ℝ)) * (H / (C : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro r _
      simp only [div_eq_mul_inv, maskMean_mul_const]
      apply (mul_inv_le_iff₀ (hr r)).mpr
      simpa [mul_comm] using prefixError_secondMoment hk hm r
    _ = _ := by simp [H]; ring

#print axioms conditional_ap_proxy_bound

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem maskMean_cauchy {K m : ℕ} (f g : Finset (Fin K) → ℝ) :
    maskMean K m (fun R => f R * g R) ^ 2 ≤
      maskMean K m (fun R => f R ^ 2) * maskMean K m (fun R => g R ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (masks K m) f g
  unfold maskMean
  rw [div_pow, ← mul_div_mul_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem maskMean_centered_square {K m : ℕ} (hm : m ≤ K)
    (f : Finset (Fin K) → ℝ) (b : ℝ) :
    maskMean K m (fun R => (f R - b) ^ 2) =
      maskMean K m (fun R => (f R - maskMean K m f) ^ 2) +
        (maskMean K m f - b) ^ 2 := by
  have expand (a : ℝ) : maskMean K m (fun R => (f R - a) ^ 2) =
      maskMean K m (fun R => f R ^ 2) - maskMean K m f * (2 * a) + a ^ 2 := by
    rw [show (fun R => (f R - a) ^ 2) =
      (fun R => (f R ^ 2 - f R * (2 * a)) + a ^ 2) by funext R; ring]
    rw [maskMean_add, maskMean_sub, maskMean_mul_const, maskMean_const hm]
  rw [expand b, expand (maskMean K m f)]
  ring

@[expose] def apErrorBound (C K : ℕ) : ℝ :=
  ((∑ r : Fin K, 1 / rank r) / (C : ℝ) ^ 2) * (2 * K)

theorem conditional_ap_variance_bound {C K m : ℕ} (hC : 0 < C)
    (hk : 1 < K) (hm : m ≤ K) :
    maskMean K m (fun R => (ap C R - maskMean K m (ap C)) ^ 2) ≤ apErrorBound C K := by
  have hb := conditional_ap_proxy_bound hC hk hm
  rw [maskMean_centered_square hm (ap C) (apProxy C K m)] at hb
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hb

/-- Squared conditional covariance is bounded by NRRG variance times the AP error bound. -/
theorem conditional_nrrg_ap_covariance_bound {C K m : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R =>
      (nrrg C s R - maskMean K m (nrrg C s)) * (ap C R - maskMean K m (ap C))) ^ 2 ≤
      maskMean K m (fun R => (nrrg C s R - maskMean K m (nrrg C s)) ^ 2) *
        apErrorBound C K := by
  apply (maskMean_cauchy _ _).trans
  exact mul_le_mul_of_nonneg_left (conditional_ap_variance_bound hC hk hm)
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

#print axioms conditional_ap_variance_bound
#print axioms conditional_nrrg_ap_covariance_bound

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

@[expose] def proxyMSE (C K : ℕ) (s : ℝ) : ℝ :=
  (∑ m : Fin (C + 1), maskMean K m.val
    (fun R => (nrrg C s R - apProxy C K m.val) ^ 2)) / ((C : ℝ) + 1)

/-- A finite error estimate for replacing AP by its deterministic hit-count proxy.
The upper and lower comparisons hold for every exponent. -/
theorem finiteMSE_proxy_sandwich {C K : ℕ} (hC : 0 < C) (hk : 1 < K)
    (hCK : C ≤ K) (s η : ℝ) (hη : 0 < η) :
    finiteMSE C K s ≤ (1 + η) * proxyMSE C K s + (1 + η⁻¹) * apErrorBound C K ∧
    proxyMSE C K s ≤ (1 + η) * finiteMSE C K s + (1 + η⁻¹) * apErrorBound C K := by
  have young (x y : ℝ) :
      (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 := by
    have h : 0 ≤ (η * x - y) ^ 2 * η⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hη.le)
    have he : (η * x - y) ^ 2 * η⁻¹ =
        (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 - (x + y) ^ 2 := by
      field_simp [hη.ne']
      ring
    linarith
  let F : Fin (C + 1) → Finset (Fin K) → ℝ := fun _ R => nrrg C s R - ap C R
  let G : Fin (C + 1) → Finset (Fin K) → ℝ :=
    fun m R => nrrg C s R - apProxy C K m.val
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
  constructor
  · exact compare F G (fun m R => by dsimp [F, G]; ring)
  · exact compare G F (fun m R => by dsimp [F, G]; ring)

#print axioms finiteMSE_proxy_sandwich

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem harmonic_eq_powerSum (C : ℕ) (s : ℝ) : harmonic C s = powerSum C s :=
  (powerSum_eq_rank_sum C s).symm

theorem rank_reciprocal_sum (K : ℕ) :
    (∑ r : Fin K, 1 / rank r) = (_root_.harmonic K : ℝ) := by
  simp only [one_div, ← Real.rpow_neg_one]
  change harmonic K 1 = _
  rw [harmonic_eq_powerSum]
  unfold powerSum _root_.harmonic
  push_cast
  simp [Real.rpow_neg_one]

theorem apErrorBound_tendsto_zero {K : ℕ → ℕ} {κ : ℝ}
    (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => apErrorBound C (K C)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := Real.tendsto_harmonic_sub_log.div_atTop hn
  have hh := hsmall.add hlog
  simp only [zero_add] at hh
  have ht : Tendsto (fun n : ℕ => (_root_.harmonic n : ℝ) / n) atTop (𝓝 0) := by
    apply hh.congr
    intro n
    simp only [← add_div, sub_add_cancel]
  have h := ((ht.comp hK).mul (hr.pow 2)).const_mul 2
  simp only [zero_mul, mul_zero] at h
  apply h.congr
  intro C
  simp only [Function.comp_apply, apErrorBound, rank_reciprocal_sum]
  by_cases hC : (C : ℝ) = 0
  · simp [hC]
  by_cases hk : (K C : ℝ) = 0
  · simp [hk]
  field_simp [hC, hk]

#print axioms apErrorBound_tendsto_zero

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

@[expose] def normalizedTotal (C K : ℕ) (s : ℝ) : ℝ :=
  ∑ r : Fin K, normalizedWeight C K s r

@[expose] def normalizedSquareMass (C K : ℕ) (s : ℝ) : ℝ :=
  ∑ r : Fin K, normalizedWeight C K s r ^ 2

theorem conditional_proxy_risk_exact {C K m : ℕ} (hk : 1 < K) (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R => (nrrg C s R - apProxy C K m) ^ 2) =
      (((m : ℝ) / K) * normalizedTotal C K s - apProxy C K m) ^ 2 +
      ((m : ℝ) / K) * (1 - (m : ℝ) / K) * ((K : ℝ) / ((K : ℝ) - 1)) *
        (normalizedSquareMass C K s - normalizedTotal C K s ^ 2 / K) := by
  rw [maskMean_centered_square hm]
  have hmean : maskMean K m (nrrg C s) = ((m : ℝ) / K) * normalizedTotal C K s := by
    rw [show nrrg (K := K) C s = (fun R => ∑ r ∈ R, normalizedWeight C K s r) from
      funext (nrrg_eq_sum_normalizedWeight C s)]
    exact maskMean_weighted hm _
  have hcenter : maskMean K m
      (fun R => (nrrg C s R - maskMean K m (nrrg C s)) ^ 2) =
      maskMean K m (fun R => nrrg C s R ^ 2) - (maskMean K m (nrrg C s)) ^ 2 := by
    have h := maskMean_centered_square hm (nrrg C s) 0
    simp only [sub_zero] at h
    linarith
  rw [hcenter, conditional_nrrg_variance hk hm, hmean]
  unfold normalizedTotal normalizedSquareMass
  ring

#print axioms conditional_proxy_risk_exact

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

@[expose] def hitMoment (C p : ℕ) : ℝ :=
  (∑ m : Fin (C + 1), ((m.val : ℝ) / C) ^ p) / ((C : ℝ) + 1)

theorem hitMoment_formulas {C : ℕ} (hC : 0 < C) :
    hitMoment C 1 = 1 / 2 ∧
    hitMoment C 2 = (2 + 1 / (C : ℝ)) / 6 ∧
    hitMoment C 3 = (1 + 1 / (C : ℝ)) / 4 ∧
    hitMoment C 4 = (2 + 1 / (C : ℝ)) *
      (3 + 3 / (C : ℝ) - 1 / (C : ℝ) ^ 2) / 30 := by
  have hs (n : ℕ) :
      (∑ i ∈ Finset.range (n + 1), (i : ℝ)) = (n : ℝ) * (n + 1) / 2 ∧
      (∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2) = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 ∧
      (∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 3) = (n : ℝ) ^ 2 * (n + 1) ^ 2 / 4 ∧
      (∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 4) =
        (n : ℝ) * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases ih with ⟨h₁, h₂, h₃, h₄⟩
      simp only [Finset.sum_range_succ (n := n + 1),
        Nat.cast_add, Nat.cast_one, h₁, h₂, h₃, h₄]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have hc' : (C : ℝ) + 1 ≠ 0 := by positivity
  rcases hs C with ⟨h₁, h₂, h₃, h₄⟩
  have hh (p : ℕ) : hitMoment C p =
      ((∑ i ∈ Finset.range (C + 1), (i : ℝ) ^ p) / (C : ℝ) ^ p) / ((C : ℝ) + 1) := by
    unfold hitMoment
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) / C) ^ p)]
    simp only [div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul]
  simp only [hh, pow_one, h₁, h₂, h₃, h₄]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hc, hc']

#print axioms hitMoment_formulas

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

@[expose] def populationCorrection (C K : ℕ) (s : ℝ) : ℝ :=
  ((K : ℝ) / ((K : ℝ) - 1)) *
    (normalizedSquareMass C K s - normalizedTotal C K s ^ 2 / K)

theorem proxyMSE_closed {C K : ℕ} (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) (s : ℝ) :
    proxyMSE C K s =
      ((C : ℝ) / K) ^ 2 *
        (normalizedTotal C K s ^ 2 * hitMoment C 2 -
          2 * normalizedTotal C K s * hitMoment C 3 + hitMoment C 4) +
      (((C : ℝ) / K) * hitMoment C 1 - ((C : ℝ) / K) ^ 2 * hitMoment C 2) *
        populationCorrection C K s := by
  let a := normalizedTotal C K s
  let b := (C : ℝ) / K
  let v := populationCorrection C K s
  let t : Fin (C + 1) → ℝ := fun m => (m.val : ℝ) / C
  have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have ht (m : Fin (C + 1)) : (m.val : ℝ) / K = b * t m := by
    dsimp [b, t]
    field_simp [hC0]
  have h (m : Fin (C + 1)) :
      maskMean K m.val (fun R => (nrrg C s R - apProxy C K m.val) ^ 2) =
        ((b ^ 2 * a ^ 2 * t m ^ 2 - (2 * b ^ 2 * a) * t m ^ 3) +
          b ^ 2 * t m ^ 4) + (b * v * t m ^ 1 - b ^ 2 * v * t m ^ 2) := by
    rw [conditional_proxy_risk_exact hk ((Nat.le_of_lt_succ m.isLt).trans hCK) s]
    unfold apProxy
    rw [ht]
    change ((b * t m) * a - (b * t m) * t m) ^ 2 +
      (b * t m) * (1 - b * t m) *
        ((K : ℝ) / ((K : ℝ) - 1)) *
        (normalizedSquareMass C K s - a ^ 2 / K) = _
    unfold v populationCorrection
    ring
  unfold proxyMSE
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ = b ^ 2 * (a ^ 2 * hitMoment C 2 - 2 * a * hitMoment C 3 + hitMoment C 4) +
    (b * hitMoment C 1 - b ^ 2 * hitMoment C 2) * v
  unfold hitMoment
  ring

#print axioms proxyMSE_closed

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem hitMoment_limits :
    Tendsto (fun C => hitMoment C 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun C => hitMoment C 2) atTop (𝓝 (1 / 3)) ∧
    Tendsto (fun C => hitMoment C 3) atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun C => hitMoment C 4) atTop (𝓝 (1 / 5)) := by
  have hi : Tendsto (fun C : ℕ => 1 / (C : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1 / 2 : ℝ))
  have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).add hi).div_const 6
  have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).add hi).div_const 4
  have hp : Tendsto (fun C : ℕ => 1 / (C : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using hi.pow 2
  have h4 := (((tendsto_const_nhds (x := (2 : ℝ))).add hi).mul
    (((tendsto_const_nhds (x := (3 : ℝ))).add (hi.const_mul 3)).sub hp)).div_const 30
  norm_num at h2 h3 h4
  refine ⟨h1.congr' ?_, h2.congr' ?_, h3.congr' ?_, h4.congr' ?_⟩
  all_goals
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
    first
    | exact (hitMoment_formulas hC).1.symm
    | simpa [one_div] using (hitMoment_formulas hC).2.1.symm
    | simpa [one_div] using (hitMoment_formulas hC).2.2.1.symm
    | simpa [div_eq_mul_inv] using (hitMoment_formulas hC).2.2.2.symm

@[expose] def proxyProfile (C : ℕ) (b a v : ℝ) : ℝ :=
  b ^ 2 * (a ^ 2 * hitMoment C 2 - 2 * a * hitMoment C 3 + hitMoment C 4) +
    (b * hitMoment C 1 - b ^ 2 * hitMoment C 2) * v

theorem proxyProfile_tendsto {B A V : ℕ → ℝ} {b a v : ℝ}
    (hb : Tendsto B atTop (𝓝 b))
    (ha : Tendsto A atTop (𝓝 a))
    (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun C => proxyProfile C (B C) (A C) (V C)) atTop
      (𝓝 (b ^ 2 * (a ^ 2 / 3 - a / 2 + 1 / 5) + (b / 2 - b ^ 2 / 3) * v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hitMoment_limits
  have h := ((hb.pow 2).mul ((((ha.pow 2).mul h2).sub
    ((ha.const_mul 2).mul h3)).add h4)).add
      (((hb.mul h1).sub ((hb.pow 2).mul h2)).mul hv)
  have he : b ^ 2 * (a ^ 2 * (1 / 3) - 2 * a * (1 / 4) + 1 / 5) +
      (b * (1 / 2) - b ^ 2 * (1 / 3)) * v =
      b ^ 2 * (a ^ 2 / 3 - a / 2 + 1 / 5) + (b / 2 - b ^ 2 / 3) * v := by ring
  rw [he] at h
  exact h

theorem proxyMSE_tendsto_of_weight_limits {K : ℕ → ℕ} {s : ℕ → ℝ} {b a v : ℝ}
    (hK : Tendsto K atTop atTop) (hCK : ∀ᶠ C in atTop, C ≤ K C)
    (hb : Tendsto (fun C : ℕ => (C : ℝ) / (K C : ℝ)) atTop (𝓝 b))
    (ha : Tendsto (fun C => normalizedTotal C (K C) (s C)) atTop (𝓝 a))
    (hv : Tendsto (fun C => populationCorrection C (K C) (s C)) atTop (𝓝 v)) :
    Tendsto (fun C => proxyMSE C (K C) (s C)) atTop
      (𝓝 (b ^ 2 * (a ^ 2 / 3 - a / 2 + 1 / 5) + (b / 2 - b ^ 2 / 3) * v)) := by
  apply (proxyProfile_tendsto hb ha hv).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), hK.eventually (eventually_ge_atTop (2 : ℕ)),
    hCK] with C hc hk hck
  exact (proxyMSE_closed hc hk hck (s C)).symm

#print axioms hitMoment_limits
#print axioms proxyMSE_tendsto_of_weight_limits

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem finiteMSE_tendsto_of_proxy {K : ℕ → ℕ} {s : ℕ → ℝ} {κ L : ℝ}
    (hK : Tendsto K atTop atTop) (hCK : ∀ᶠ C in atTop, C ≤ K C)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hL : 0 ≤ L)
    (hproxy : Tendsto (fun C => proxyMSE C (K C) (s C)) atTop (𝓝 L)) :
    Tendsto (fun C => finiteMSE C (K C) (s C)) atTop (𝓝 L) := by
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
  have hf := finiteMSE_proxy_sandwich hc hk hck (s C) η hη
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

#print axioms finiteMSE_tendsto_of_proxy

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem normalizedTotal_eq {C K : ℕ} (hCK : C ≤ K) (s : ℝ) :
    normalizedTotal C K s = powerSum K s / powerSum C s := by
  simp only [normalizedTotal, normalizedWeight, min_eq_left hCK, harmonic_eq_powerSum,
    powerSum_eq_rank_sum, div_eq_mul_inv, Finset.sum_mul]
  rfl

theorem normalizedSquareMass_eq {C K : ℕ} (hCK : C ≤ K) (s : ℝ) :
    normalizedSquareMass C K s = powerSum K (2 * s) / powerSum C s ^ 2 := by
  unfold normalizedSquareMass normalizedWeight
  simp only [min_eq_left hCK, harmonic_eq_powerSum, div_pow]
  rw [powerSum_eq_rank_sum K]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  unfold rank
  rw [pow_two, ← Real.rpow_add (show 0 < (r.val : ℝ) + 1 by positivity)]
  congr 1
  ring

theorem eventual_cutoff {K : ℕ → ℕ} {κ : ℝ} (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    (∀ᶠ C in atTop, C ≤ K C) ∧ Tendsto K atTop atTop := by
  have hh := hr.eventually (lt_mem_nhds hκ)
  have he : ∀ᶠ C in atTop, C ≤ K C := by
    filter_upwards [hh, eventually_ge_atTop (1 : ℕ)] with C h hc
    have hc' : (0 : ℝ) < C := by exact_mod_cast hc
    have h' := (lt_div_iff₀ hc').mp h
    exact_mod_cast (show (C : ℝ) ≤ K C by linarith)
  exact ⟨he, tendsto_atTop_mono' atTop he tendsto_id⟩

theorem shifted_cutoff_ratio {K : ℕ → ℕ} {κ : ℝ}
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C : ℕ => ((K C : ℝ) + 1) / ((C : ℝ) + 1)) atTop (𝓝 κ) := by
  have hi : Tendsto (fun C : ℕ => (C : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (hr.add hi).div ((tendsto_const_nhds (x := (1 : ℝ))).add hi)
    (by norm_num)
  simp only [add_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hc
  have hC : (0 : ℝ) < C := by exact_mod_cast hc
  change ((K C : ℝ) / C + (C : ℝ)⁻¹) / (1 + (C : ℝ)⁻¹) = _
  field_simp [hC.ne', show (C : ℝ) + 1 ≠ 0 by positivity]

#print axioms normalizedSquareMass_eq
#print axioms eventual_cutoff
#print axioms shifted_cutoff_ratio

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem powerSum_pos {C : ℕ} (hC : 0 < C) (s : ℝ) : 0 < powerSum C s := by
  unfold powerSum
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_range.mpr hC, by norm_num⟩

theorem powerSum_tendsto_atTop_of_le_one {s : ℝ} (hs : s ≤ 1) :
    Tendsto (fun C => powerSum C s) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := Real.tendsto_log_atTop.comp hcast
  apply tendsto_atTop_mono _ h
  intro C
  have hl : Real.log ((C : ℝ) + 1) ≤ (_root_.harmonic C : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic C
  exact hl.trans (by
    change (_root_.harmonic C : ℝ) ≤ powerSum C s
    rw [← partialPower_one]
    apply Finset.sum_le_sum
    intro i _
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg i))
      (neg_le_neg hs))

theorem normalizedTotal_fixed_limit {K : ℕ → ℕ} {κ s : ℝ} (hκ : 1 < κ) (hs : 0 ≤ s)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => normalizedTotal C (K C) s) atTop (𝓝 (if s < 1 then κ ^ (1-s) else 1)) := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have hκ' : 0 < κ := by linarith
  have h : Tendsto (fun C => powerSum (K C) s / powerSum C s) atTop
      (𝓝 (if s < 1 then κ ^ (1-s) else 1)) := by
    by_cases hs' : s < 1
    · rw [ite_eq_left hs']
      exact partialPower_ratio_below_one hs hs' hκ' hK (shifted_cutoff_ratio hr)
    · rw [ite_eq_right hs']
      rcases (le_of_not_gt hs').eq_or_lt with he | he
      · subst s
        exact partialPower_ratio_at_one hK hr hκ'
      · exact powerSum_ratio_tendsto_one he hK
  exact h.congr' (hCK.mono fun C hC => (normalizedTotal_eq hC s).symm)

theorem normalizedSquareMass_fixed_limit {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 1 < κ) (hs : 0 ≤ s)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => normalizedSquareMass C (K C) s) atTop
      (𝓝 (if s ≤ 1 then 0 else realZeta (2 * s) / realZeta s ^ 2)) := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  by_cases h₁ : s ≤ 1
  · rw [ite_eq_left h₁]
    have h := (normalizedTotal_fixed_limit hκ hs hr).div_atTop
      (powerSum_tendsto_atTop_of_le_one h₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Filter.Eventually.of_forall fun C => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_
    filter_upwards [hCK, eventually_ge_atTop (1 : ℕ)] with C hck hc
    rw [normalizedSquareMass_eq hck s, normalizedTotal_eq hck s]
    have hc' := powerSum_pos hc s
    rw [pow_two, ← div_div]
    apply div_le_div_of_nonneg_right _ hc'.le
    apply div_le_div_of_nonneg_right _ hc'.le
    unfold powerSum
    apply Finset.sum_le_sum
    intro i _
    exact Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by linarith)
  · rw [ite_eq_right h₁]
    exact (squared_weight_mass_limit (lt_of_not_ge h₁) hK).congr'
      (hCK.mono fun C hC => (normalizedSquareMass_eq hC s).symm)

#print axioms normalizedTotal_fixed_limit
#print axioms normalizedSquareMass_fixed_limit

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem reciprocal_cutoff_ratio {K : ℕ → ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C : ℕ => (C : ℝ) / (K C : ℝ)) atTop (𝓝 (1 / κ)) := by
  simpa only [inv_div, one_div] using hr.inv₀ hκ

theorem populationCorrection_limit {K : ℕ → ℕ} {s : ℕ → ℝ} {a v : ℝ}
    (hK : Tendsto K atTop atTop)
    (ha : Tendsto (fun C => normalizedTotal C (K C) (s C)) atTop (𝓝 a))
    (hv : Tendsto (fun C => normalizedSquareMass C (K C) (s C)) atTop (𝓝 v)) :
    Tendsto (fun C => populationCorrection C (K C) (s C)) atTop (𝓝 v) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hK
  have hsub : Tendsto (fun C => (K C : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [tendsto_atTop.1 ht (x + 1)] with C hC
    exact le_sub_iff_add_le.mpr hC
  have hfac := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsub).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add] at hfac
  have hfac' : Tendsto (fun C => (K C : ℝ) / ((K C : ℝ) - 1)) atTop (𝓝 1) := by
    apply hfac.congr'
    filter_upwards [hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hk
    have hk' : (1 : ℝ) < K C := by exact_mod_cast (show 1 < K C by omega)
    change 1 / ((K C : ℝ) - 1) + 1 = _
    field_simp [(sub_pos.mpr hk').ne']
    ring
  simpa only [sub_zero, one_mul, populationCorrection, Function.comp_apply] using
    hfac'.mul (hv.sub ((ha.pow 2).div_atTop ht))

theorem finiteMSE_fixed_limit {K : ℕ → ℕ} {κ s : ℝ} (hκ : 1 < κ) (hs : 0 ≤ s)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => finiteMSE C (K C) s) atTop (𝓝 (limitingRisk κ realZeta s)) := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have hκ0 : 0 < κ := by linarith
  have hb := reciprocal_cutoff_ratio hκ0.ne' hr
  have ha := normalizedTotal_fixed_limit hκ hs hr
  have hv := populationCorrection_limit hK ha (normalizedSquareMass_fixed_limit hκ hs hr)
  have hp := proxyMSE_tendsto_of_weight_limits hK hCK hb ha hv
  have he : (1 / κ) ^ 2 *
      ((if s < 1 then κ ^ (1 - s) else 1) ^ 2 / 3 -
        (if s < 1 then κ ^ (1 - s) else 1) / 2 + 1 / 5) +
      (1 / κ / 2 - (1 / κ) ^ 2 / 3) *
        (if s ≤ 1 then 0 else realZeta (2 * s) / realZeta s ^ 2) =
      limitingRisk κ realZeta s := by
    unfold limitingRisk
    rcases lt_trichotomy s 1 with hl | he | hu
    · rw [ite_eq_left hl, ite_eq_left hl.le, ite_eq_left hl.le]
      have h : κ ^ (1 - s) = κ * κ ^ (-s) := by
        rw [sub_eq_add_neg, Real.rpow_add hκ0, Real.rpow_one]
      rw [h]
      simp only [mul_zero, add_zero, meanRisk]
      field_simp [hκ0.ne']
    · subst s
      simp only [lt_irrefl, ite_false, le_refl, ite_true, mul_zero, add_zero]
      rw [show κ ^ (-(1 : ℝ)) = 1 / κ by simp [Real.rpow_neg_one, one_div],
        meanRisk_at_reciprocal hκ0.ne']
      unfold floorRisk
      ring
    · rw [ite_eq_right hu.not_gt, ite_eq_right hu.not_ge, ite_eq_right hu.not_ge]
      unfold floorRisk
      ring
  rw [he] at hp
  have hp0 : 0 ≤ limitingRisk κ realZeta s :=
    ge_of_tendsto hp (Filter.Eventually.of_forall fun C => by
      unfold proxyMSE maskMean
      exact div_nonneg (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        (by positivity))
  exact finiteMSE_tendsto_of_proxy hK hCK hr hp0 hp

#print axioms finiteMSE_fixed_limit

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem normalizedTotal_ge_one {C K : ℕ} (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    1 ≤ normalizedTotal C K s := by
  rw [normalizedTotal_eq hCK s, le_div_iff₀ (powerSum_pos hC s), one_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hCK) (fun _ _ _ => by
    positivity)

theorem normalizedTotal_antitone {C K : ℕ} (hC : 0 < C) (hCK : C ≤ K) :
    Antitone (normalizedTotal C K) := by
  intro s t hst
  rw [normalizedTotal_eq hCK t, normalizedTotal_eq hCK s]
  apply (div_le_div_iff₀ (powerSum_pos hC t) (powerSum_pos hC s)).mpr
  let w (s : ℝ) (i : ℕ) := ((i : ℝ) + 1) ^ (-s)
  have splitSum (u : ℝ) : powerSum K u =
      powerSum C u + ∑ j ∈ Finset.range (K - C), w u (C + j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hCK]
    exact Finset.sum_range_add (w u) C (K - C)
  rw [splitSum s, splitSum t]
  simp only [add_mul]
  rw [mul_comm (powerSum C t) (powerSum C s)]
  apply add_le_add_right
  unfold powerSum
  change (∑ j ∈ Finset.range (K - C), w t (C + j)) *
    (∑ i ∈ Finset.range C, w s i) ≤
    (∑ j ∈ Finset.range (K - C), w s (C + j)) * (∑ i ∈ Finset.range C, w t i)
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j _
  let x : ℝ := (i : ℝ) + 1
  let y : ℝ := ((C + j : ℕ) : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hxy : x ≤ y := by
    have hh : i ≤ C + j := by have := Finset.mem_range.mp hi; omega
    dsimp [x, y]
    exact add_le_add_left (by exact_mod_cast hh) 1
  have hp := Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hst)
  change y ^ (-t) * x ^ (-s) ≤ y ^ (-s) * x ^ (-t)
  conv in x ^ (-s) => rw [show -s = -t + (t - s) by ring, Real.rpow_add hx]
  conv in y ^ (-s) => rw [show -s = -t + (t - s) by ring, Real.rpow_add hy]
  calc
    _ = (y ^ (-t) * x ^ (-t)) * x ^ (t - s) := by ring
    _ ≤ (y ^ (-t) * x ^ (-t)) * y ^ (t - s) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

theorem populationCorrection_nonneg {C K : ℕ} (hk : 1 < K) (s : ℝ) :
    0 ≤ populationCorrection C K s := by
  let w := normalizedWeight C K s
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) w (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hk' : (1 : ℝ) < K := by exact_mod_cast hk
  have h' := (div_le_iff₀ (show 0 < (K : ℝ) by linarith)).mpr h
  unfold populationCorrection normalizedSquareMass normalizedTotal
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h')

theorem populationCorrection_uniform_lower {C K : ℕ} (hC : 0 < C) (hk : 1 < K)
    {a s : ℝ} (ha : 1 < a) (has : a ≤ s)
    (hlarge : 2 * (realZeta a) ^ 4 ≤ (K : ℝ)) :
    (1 / realZeta a) ^ 2 / 2 ≤ populationCorrection C K s := by
  have hm : 1 ≤ K := by omega
  have h := conditional_nrrg_variance_above_one hC hk hm ha has hlarge
  rw [conditional_nrrg_variance hk hm] at h
  have hk' : (1 : ℝ) < K := by exact_mod_cast hk
  have hf : 0 < (1 / (K : ℝ)) * (1 - 1 / (K : ℝ)) := by
    apply mul_pos (by positivity)
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (K : ℝ))).mpr (by simpa using hk'))
  apply (le_of_mul_le_mul_left ?_ hf)
  simpa only [Nat.cast_one, populationCorrection, normalizedSquareMass, normalizedTotal,
    ← mul_assoc] using h

#print axioms normalizedTotal_antitone
#print axioms populationCorrection_uniform_lower

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem hitMoment_nonneg (C p : ℕ) : 0 ≤ hitMoment C p := by
  unfold hitMoment
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

theorem hitMoment_antitone (C : ℕ) : Antitone (hitMoment C) := by
  intro p q hpq
  unfold hitMoment
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro m _
  have hm : (m.val : ℝ) ≤ C := by exact_mod_cast Nat.le_of_lt_succ m.isLt
  have hx : 0 ≤ (m.val : ℝ) / C := by positivity
  have hy : (m.val : ℝ) / C ≤ 1 := div_le_one_of_le₀ hm (by positivity)
  exact pow_le_pow_of_le_one hx hy hpq

theorem proxyProfile_mono {C : ℕ} {b a A v V : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ha : 1 ≤ a) (hA : a ≤ A) (hV : v ≤ V) :
    proxyProfile C b a v ≤ proxyProfile C b A V := by
  have h2 := hitMoment_nonneg C 2
  have h23 : hitMoment C 3 ≤ hitMoment C 2 := hitMoment_antitone C (by decide)
  have h12 : hitMoment C 2 ≤ hitMoment C 1 := hitMoment_antitone C (by decide)
  have hh := mul_le_mul_of_nonneg_right (show 2 ≤ A + a by linarith) h2
  have hc : 0 ≤ (A + a) * hitMoment C 2 - 2 * hitMoment C 3 := by linarith
  have hv : 0 ≤ b * hitMoment C 1 - b ^ 2 * hitMoment C 2 := by
    have h := (mul_le_mul_of_nonneg_right hb1 h2).trans (by simpa using h12)
    have h' := mul_nonneg hb0 (sub_nonneg.mpr h)
    nlinarith only [h']
  have hmain := mul_nonneg (sq_nonneg b)
    (mul_nonneg (sub_nonneg.mpr hA) hc)
  have hvariance := mul_nonneg hv (sub_nonneg.mpr hV)
  unfold proxyProfile
  nlinarith only [hmain, hvariance]

/-- A deterministic lower profile valid for every exponent with the given weight bounds. -/
theorem proxyMSE_lower_profile {C K : ℕ} (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K)
    {s a v : ℝ} (ha : 1 ≤ a)
    (hA : a ≤ normalizedTotal C K s) (hV : v ≤ populationCorrection C K s) :
    proxyProfile C ((C : ℝ) / K) a v ≤ proxyMSE C K s := by
  rw [proxyMSE_closed hC hk hCK s]
  exact proxyProfile_mono (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hCK) (by positivity)) ha hA hV

#print axioms proxyMSE_lower_profile

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem eventual_finiteMSE_lower {K : ℕ → ℕ} {κ L T : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hTL : T < L) (P : ℝ → Prop) (profile : ℕ → ℝ)
    (hlim : Tendsto profile atTop (𝓝 L))
    (hlo : ∀ᶠ C in atTop, ∀ s, P s → profile C ≤ proxyMSE C (K C) s) :
    ∀ᶠ C in atTop, ∀ s, P s → T ≤ finiteMSE C (K C) s := by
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
  have hf := (finiteMSE_proxy_sandwich hc hk hck s η hη).2
  by_contra! ht
  have hmul := mul_lt_mul_of_pos_left ht (show 0 < 1 + η by positivity)
  have hd' : L - T = 4 * δ := by dsimp [δ]; ring
  nlinarith [(abs_lt.mp hL).1]

theorem finiteMSE_uniform_floor {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, ∀ s : ℝ, floorRisk κ - ε ≤ finiteMSE C (K C) s := by
  obtain ⟨hCK, hK⟩ := eventual_cutoff hκ hr
  have hb := reciprocal_cutoff_ratio (show κ ≠ 0 by linarith) hr
  have hl := proxyProfile_tendsto hb (tendsto_const_nhds (x := (1 : ℝ)))
    (tendsto_const_nhds (x := (0 : ℝ)))
  have he : (1 / κ) ^ 2 * ((1 : ℝ) ^ 2 / 3 - 1 / 2 + 1 / 5) +
      (1 / κ / 2 - (1 / κ) ^ 2 / 3) * 0 = floorRisk κ := by unfold floorRisk; ring
  rw [he] at hl
  have h := eventual_finiteMSE_lower hκ hr (show floorRisk κ - ε < floorRisk κ by linarith)
    (fun _ => True) _ hl (by
      filter_upwards [hCK, eventually_ge_atTop (1 : ℕ),
        hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hck hc hk
      intro s _
      exact proxyMSE_lower_profile hc hk hck le_rfl (normalizedTotal_ge_one hc hck s)
        (populationCorrection_nonneg hk s))
  exact h.mono fun C h s => h s trivial

#print axioms finiteMSE_uniform_floor

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem finiteMSE_uniform_gap {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 1 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ C in atTop,
      ∀ s : ℝ, 0 ≤ s → ε ≤ |s - 1| → floorRisk κ + δ ≤ finiteMSE C (K C) s := by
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
  intro s _ hs
  rcases le_abs.mp (heε.trans hs) with h | h
  · exact hup s (by linarith)
  · exact hlo s (by linarith)

/-- Proportional cutoffs select exponent one under uniform hit counts and rank sets. -/
theorem finiteMSE_argmin_convergence {K : ℕ → ℕ} {κ : ℝ} (hκ : 1 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (sstar : ℕ → ℝ) (hstar : ∀ C, 0 ≤ sstar C)
    (hmin : ∀ C s, 0 ≤ s → finiteMSE C (K C) (sstar C) ≤ finiteMSE C (K C) s) :
    Tendsto sstar atTop (𝓝 1) ∧
      Tendsto (fun C => finiteMSE C (K C) (sstar C)) atTop (𝓝 (floorRisk κ)) := by
  have hbase := finiteMSE_fixed_limit hκ (s := 1) zero_le_one hr
  rw [limitingRisk_at_one realZeta (show κ ≠ 0 by linarith)] at hbase
  exact argmin_convergence_of_uniform_gap (fun C => finiteMSE C (K C)) sstar _
    hstar hmin hbase (fun ε hε => (finiteMSE_uniform_floor hκ hr hε).mono
      (fun C h => h (sstar C))) (finiteMSE_uniform_gap hκ hr)

#print axioms finiteMSE_uniform_gap
#print axioms finiteMSE_argmin_convergence

end
end NRRGProportionalCutoff

end
