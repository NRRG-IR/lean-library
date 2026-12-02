import NRRG.Cutoff.Proportional.Convergence

/-! # Limits -/

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Uniform sampling over feasible hit counts and their rank sets. -/
def feasibleMSE (C K : ℕ) (s : ℝ) : ℝ :=
  (∑ m : Fin (min C K + 1), maskMean K m.val
    (fun R => (nrrg C s R - ap C R) ^ 2)) / ((min C K : ℕ) + 1 : ℝ)

theorem feasibleMSE_eq {C K : ℕ} (h : C ≤ K) (s : ℝ) :
    feasibleMSE C K s = finiteMSE C K s := by
  change (fun d : ℕ => (∑ m : Fin (d + 1), maskMean K m.val
    (fun R => (nrrg C s R - ap C R) ^ 2)) / ((d : ℝ) + 1)) (min C K) = _
  rw [min_eq_left h]
  rfl

def feasibleProxyMSE (C K : ℕ) (s : ℝ) : ℝ :=
  (∑ m : Fin (min C K + 1), maskMean K m.val
    (fun R => (nrrg C s R - apProxy C K m.val) ^ 2)) / ((min C K : ℕ) + 1 : ℝ)

/-- A finite error estimate for replacing AP by its deterministic hit-count proxy.
The upper and lower comparisons hold for every exponent. -/
theorem feasibleMSE_proxy_sandwich {C K : ℕ} (hC : 0 < C) (hk : 1 < K)
    (s η : ℝ) (hη : 0 < η) :
    feasibleMSE C K s ≤ (1 + η) * feasibleProxyMSE C K s + (1 + η⁻¹) * apErrorBound C K ∧
    feasibleProxyMSE C K s ≤ (1 + η) * feasibleMSE C K s + (1 + η⁻¹) * apErrorBound C K := by
  have young (x y : ℝ) :
      (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 := by
    have h : 0 ≤ (η * x - y) ^ 2 * η⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hη.le)
    have he : (η * x - y) ^ 2 * η⁻¹ =
        (1 + η) * x ^ 2 + (1 + η⁻¹) * y ^ 2 - (x + y) ^ 2 := by
      field_simp [hη.ne']
      ring
    linarith
  let F : Fin (min C K + 1) → Finset (Fin K) → ℝ := fun _ R => nrrg C s R - ap C R
  let G : Fin (min C K + 1) → Finset (Fin K) → ℝ :=
    fun m R => nrrg C s R - apProxy C K m.val
  have compare (U V : Fin (min C K + 1) → Finset (Fin K) → ℝ)
      (hp : ∀ m R, (U m R - V m R) ^ 2 = (ap C R - apProxy C K m.val) ^ 2) :
      (∑ m, maskMean K m.val (fun R => (U m R) ^ 2)) / ((min C K : ℕ) + 1 : ℝ) ≤
      (1 + η) * ((∑ m, maskMean K m.val (fun R => (V m R) ^ 2)) / ((min C K : ℕ) + 1 : ℝ)) +
        (1 + η⁻¹) * apErrorBound C K := by
    have ht (m : Fin (min C K + 1)) :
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
        (conditional_ap_proxy_bound hC hk ((Nat.le_of_lt_succ m.isLt).trans (min_le_right C K)))
        (by positivity)
    have hn : 0 < ((min C K : ℕ) : ℝ) + 1 := by positivity
    calc
      _ ≤ (∑ m : Fin (min C K + 1), (maskMean K m.val (fun R => (V m R) ^ 2) * (1 + η) +
          apErrorBound C K * (1 + η⁻¹))) / ((min C K : ℕ) + 1 : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => ht m) hn.le
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hn.ne']
  constructor
  · exact compare F G (fun m R => by dsimp [F, G]; ring)
  · exact compare G F (fun m R => by dsimp [F, G]; ring)


theorem feasibleMSE_tendsto_of_proxy {K : ℕ → ℕ} {s : ℕ → ℝ} {κ L : ℝ}
    (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hL : 0 ≤ L)
    (hproxy : Tendsto (fun C => feasibleProxyMSE C (K C) (s C)) atTop (𝓝 L)) :
    Tendsto (fun C => feasibleMSE C (K C) (s C)) atTop (𝓝 L) := by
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
  filter_upwards [hp, hb, eventually_ge_atTop (1 : ℕ),
    hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hp hb hc hk
  rw [Real.dist_eq, sub_zero] at hb
  rw [Real.dist_eq] at hp ⊢
  have hp' := abs_lt.mp hp
  have hf := feasibleMSE_proxy_sandwich hc hk (s C) η hη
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


theorem feasibleProxyMSE_closed {C K : ℕ} (hC : 0 < C) (hk : 1 < K) (s : ℝ) :
    feasibleProxyMSE C K s =
      ((min C K : ℕ) / (K : ℝ)) ^ 2 *
        (normalizedTotal C K s ^ 2 * hitMoment (min C K) 2 -
          2 * ((min C K : ℕ) / (C : ℝ)) * normalizedTotal C K s *
            hitMoment (min C K) 3 + ((min C K : ℕ) / (C : ℝ)) ^ 2 * hitMoment (min C K) 4) +
      (((min C K : ℕ) / (K : ℝ)) * hitMoment (min C K) 1 -
        ((min C K : ℕ) / (K : ℝ)) ^ 2 * hitMoment (min C K) 2) *
        populationCorrection C K s := by
  let d : ℝ := (min C K : ℕ) / (C : ℝ)
  let a := normalizedTotal C K s
  let b := ((min C K : ℕ) : ℝ) / K
  let v := populationCorrection C K s
  let t : Fin (min C K + 1) → ℝ := fun m => (m.val : ℝ) / (min C K : ℕ)
  have hC0 : ((min C K : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < min C K by omega).ne'
  have ht (m : Fin (min C K + 1)) : (m.val : ℝ) / K = b * t m := by
    dsimp [b, t]
    field_simp [hC0]
  have h (m : Fin (min C K + 1)) :
      maskMean K m.val (fun R => (nrrg C s R - apProxy C K m.val) ^ 2) =
        ((b ^ 2 * a ^ 2 * t m ^ 2 - (2 * b ^ 2 * d * a) * t m ^ 3) +
          b ^ 2 * d ^ 2 * t m ^ 4) + (b * v * t m ^ 1 - b ^ 2 * v * t m ^ 2) := by
    rw [conditional_proxy_risk_exact hk ((Nat.le_of_lt_succ m.isLt).trans (min_le_right C K)) s]
    unfold apProxy
    have hmt : (m.val : ℝ) / C = d * t m := by
      dsimp [d, t]
      field_simp [hC0]
    rw [ht, hmt]
    change ((b * t m) * a - (b * t m) * (d * t m)) ^ 2 +
      (b * t m) * (1 - b * t m) *
        ((K : ℝ) / ((K : ℝ) - 1)) *
        (normalizedSquareMass C K s - a ^ 2 / K) = _
    unfold v populationCorrection
    ring
  unfold feasibleProxyMSE
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ = b ^ 2 * (a ^ 2 * hitMoment (min C K) 2 - 2 * d * a * hitMoment (min C K) 3 +
    d ^ 2 * hitMoment (min C K) 4) +
    (b * hitMoment (min C K) 1 - b ^ 2 * hitMoment (min C K) 2) * v
  unfold hitMoment
  ring


theorem feasible_cutoff_ratios {K : ℕ → ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C : ℕ => ((min C (K C) : ℕ) : ℝ) / (C : ℝ)) atTop (𝓝 (min 1 κ)) ∧
    Tendsto (fun C : ℕ => ((min C (K C) : ℕ) : ℝ) / (K C : ℝ)) atTop (𝓝 (min 1 (1 / κ))) ∧
    Tendsto K atTop atTop ∧ Tendsto (fun C => min C (K C)) atTop atTop := by
  have hrpos := hr.eventually (lt_mem_nhds (show κ / 2 < κ by linarith))
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro N
    have hdiv := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((N : ℝ) / (κ / 2)))
    filter_upwards [hrpos, hdiv, eventually_ge_atTop (1 : ℕ)] with C hp hd hc
    have hc' : (0 : ℝ) < C := by exact_mod_cast hc
    have hn : (N : ℝ) ≤ K C := ((div_le_iff₀ (show 0 < κ / 2 by positivity)).mp hd).trans
      (by
        have hh := (lt_div_iff₀ hc').mp hp
        simpa only [mul_comm] using hh.le)
    exact_mod_cast hn
  have hD : Tendsto (fun C => min C (K C)) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N, tendsto_atTop.1 hK N] with C hc hk
    exact le_min hc hk
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).min hr
  have hb := (tendsto_const_nhds (x := (1 : ℝ))).min (reciprocal_cutoff_ratio hκ.ne' hr)
  refine ⟨hd.congr' ?_, ?_, hK, hD⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hc
    have hc' : (0 : ℝ) < C := by exact_mod_cast hc
    rw [Nat.cast_min, ← min_div_div_right hc'.le, div_self hc'.ne']
  · rw [min_comm] at hb
    rw [min_comm]
    apply hb.congr'
    filter_upwards [tendsto_atTop.1 hK 1] with C hk
    have hk' : (0 : ℝ) < K C := by exact_mod_cast hk
    rw [Nat.cast_min, ← min_div_div_right hk'.le, div_self hk'.ne', min_comm]

theorem feasible_weight_limits {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hs : 0 ≤ s)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => normalizedTotal C (K C) s) atTop (𝓝 1) ∧
    Tendsto (fun C => normalizedSquareMass C (K C) s) atTop
      (𝓝 (if s ≤ 1 then 0 else realZeta (2 * s) / realZeta s ^ 2)) := by
  obtain ⟨_, hb, hK, hD⟩ := feasible_cutoff_ratios hκ hr
  let D := fun C => min C (K C)
  have hb1 : (1 : ℝ) ≤ 1 / κ := (le_div_iff₀ hκ).mpr (by simpa using hκ1)
  rw [min_eq_left hb1] at hb
  have hKD : Tendsto (fun C => (K C : ℝ) / (D C : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hb.inv₀ one_ne_zero
  have hratio : Tendsto (fun C => powerSum (K C) s / powerSum (D C) s) atTop (𝓝 1) := by
    rcases lt_trichotomy s 1 with hl | he | hu
    · have hi : Tendsto (fun C => (D C : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
      have hshift : Tendsto (fun C => ((K C : ℝ) + 1) / ((D C : ℝ) + 1)) atTop (𝓝 1) := by
        have hh := (hKD.add hi).div ((tendsto_const_nhds (x := (1 : ℝ))).add hi)
          (by norm_num)
        simp only [add_zero, div_one] at hh
        apply hh.congr'
        filter_upwards [tendsto_atTop.1 hD 1] with C hc
        have hD0 : (0 : ℝ) < D C := by exact_mod_cast hc
        change ((K C : ℝ) / (D C : ℝ) + (D C : ℝ)⁻¹) / (1 + (D C : ℝ)⁻¹) = _
        field_simp [hD0.ne', show (D C : ℝ) + 1 ≠ 0 by positivity]
      have h := partialPower_scaled_limit hs hl
      have hz : (1 : ℝ) / (1 - s) ≠ 0 := one_div_ne_zero (sub_pos.mpr hl).ne'
      have hn := (h.comp hK).div (h.comp hD) hz
      rw [div_self hz] at hn
      have hp := hshift.rpow_const (p := 1 - s) (Or.inl one_ne_zero)
      have hh := hn.mul hp
      simp only [Real.one_rpow, mul_one] at hh
      apply hh.congr
      intro C
      simp only [Function.comp_apply, Pi.div_apply]
      have hA : 0 < (K C : ℝ) + 1 := by positivity
      have hB : 0 < (D C : ℝ) + 1 := by positivity
      rw [Real.div_rpow hA.le hB.le]
      change (powerSum (K C) s / _ / (powerSum (D C) s / _)) * _ = _
      field_simp [(Real.rpow_pos_of_pos hA (1 - s)).ne',
        (Real.rpow_pos_of_pos hB (1 - s)).ne']
      rfl
    · subst s
      have hp := (partialPower_one_div_log.comp hK).div
        (partialPower_one_div_log.comp hD) one_ne_zero
      have hlog := Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
      have hd := (Real.continuousAt_log one_ne_zero).tendsto.comp hKD
      rw [Real.log_one] at hd
      have hh := (hd.div_atTop hlog).add (tendsto_const_nhds (x := (1 : ℝ)))
      simp only [zero_add] at hh
      have hlogs : Tendsto (fun C => Real.log (K C) / Real.log (D C)) atTop (𝓝 1) := by
        apply hh.congr'
        filter_upwards [tendsto_atTop.1 hD 2, tendsto_atTop.1 hK 2] with C hd hk
        have hd' : (1 : ℝ) < D C := by exact_mod_cast (show 1 < D C from hd)
        have hk' : (0 : ℝ) < K C := by exact_mod_cast (show 0 < K C by omega)
        change Real.log ((K C : ℝ) / (D C : ℝ)) / Real.log (D C) + 1 = _
        rw [Real.log_div hk'.ne' (by linarith : (D C : ℝ) ≠ 0)]
        field_simp [(Real.log_pos hd').ne']
        ring
      have hh := hp.mul hlogs
      simp only [div_self one_ne_zero, mul_one] at hh
      apply hh.congr'
      filter_upwards [tendsto_atTop.1 hD 2, tendsto_atTop.1 hK 2] with C hd hk
      have hd' : (1 : ℝ) < D C := by exact_mod_cast (show 1 < D C from hd)
      have hk' : (1 : ℝ) < K C := by exact_mod_cast (show 1 < K C by omega)
      change (powerSum (K C) 1 / Real.log (K C) /
        (powerSum (D C) 1 / Real.log (D C))) * _ = _
      field_simp [(Real.log_pos hd').ne', (Real.log_pos hk').ne']
    · have h := (powerSum_tendsto_realZeta hu)
      have hh := (h.comp hK).div (h.comp hD) (realZeta_pos hu).ne'
      rwa [div_self (realZeta_pos hu).ne'] at hh
  have htotal (C : ℕ) :
      normalizedTotal C (K C) s = powerSum (K C) s / powerSum (D C) s := by
    simp only [normalizedTotal, normalizedWeight, harmonic_eq_powerSum, D,
      powerSum_eq_rank_sum (K C), div_eq_mul_inv, Finset.sum_mul]
    rfl
  have hsquare (C : ℕ) :
      normalizedSquareMass C (K C) s = powerSum (K C) (2 * s) / powerSum (D C) s ^ 2 := by
    have he : normalizedSquareMass C (K C) s = normalizedSquareMass (D C) (K C) s := by
      simp only [normalizedSquareMass, normalizedWeight, D, min_assoc, min_self]
    rw [he, normalizedSquareMass_eq (min_le_right C (K C)) s]
  refine ⟨hratio.congr (fun C => (htotal C).symm), ?_⟩
  by_cases hl : s ≤ 1
  · rw [ite_eq_left hl]
    have h := hratio.div_atTop ((powerSum_tendsto_atTop_of_le_one hl).comp hD)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Filter.Eventually.of_forall fun C => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_
    filter_upwards with C
    rw [hsquare, pow_two, ← div_div]
    have hpos : 0 ≤ powerSum (D C) s := Finset.sum_nonneg fun _ _ => by positivity
    apply div_le_div_of_nonneg_right _ hpos
    apply div_le_div_of_nonneg_right _ hpos
    apply Finset.sum_le_sum
    intro i _
    exact Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by linarith)
  · rw [ite_eq_right hl]
    have hu := lt_of_not_ge hl
    have h := ((powerSum_tendsto_realZeta (show 1 < 2 * s by linarith)).comp hK).div
      (((powerSum_tendsto_realZeta hu).comp hD).pow 2)
      (pow_ne_zero 2 (realZeta_pos hu).ne')
    exact h.congr fun C => (hsquare C).symm

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

/-- Fixed-exponent limit under uniform feasible hit counts. -/
theorem feasibleMSE_fixed_limit_le_one {K : ℕ → ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hs : 0 ≤ s)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleMSE C (K C) s) atTop
      (𝓝 (1 / 3 - κ / 2 + κ ^ 2 / 5 +
        (if s ≤ 1 then 0 else realZeta (2 * s) / realZeta s ^ 2) / 6)) := by
  obtain ⟨hd, hb, hK, hD⟩ := feasible_cutoff_ratios hκ hr
  obtain ⟨ha, hv⟩ := feasible_weight_limits hκ hκ1 hs hr
  let v := if s ≤ 1 then 0 else realZeta (2 * s) / realZeta s ^ 2
  have hv' := populationCorrection_limit hK ha hv
  rw [min_eq_right hκ1] at hd
  have hb1 : (1 : ℝ) ≤ 1 / κ := (le_div_iff₀ hκ).mpr (by simpa using hκ1)
  rw [min_eq_left hb1] at hb
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hitMoment_limits
  have h := ((hb.pow 2).mul ((((ha.pow 2).mul (hm2.comp hD)).sub
    (((hd.mul ha).const_mul 2).mul (hm3.comp hD))).add
      ((hd.pow 2).mul (hm4.comp hD)))).add
      (((hb.mul (hm1.comp hD)).sub ((hb.pow 2).mul (hm2.comp hD))).mul hv')
  have he : (1 : ℝ) ^ 2 * (1 ^ 2 * (1 / 3) -
      2 * (κ * 1) * (1 / 4) + κ ^ 2 * (1 / 5)) +
        (1 * (1 / 2) - 1 ^ 2 * (1 / 3)) * v =
      1 / 3 - κ / 2 + κ ^ 2 / 5 + v / 6 := by ring
  rw [he] at h
  have hp : Tendsto (fun C => feasibleProxyMSE C (K C) s) atTop
      (𝓝 (1 / 3 - κ / 2 + κ ^ 2 / 5 + v / 6)) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_atTop.1 hK 2] with C hc hk
    rw [feasibleProxyMSE_closed hc hk s]
    simp only [Function.comp_apply]
    ring
  have hp0 : 0 ≤ 1 / 3 - κ / 2 + κ ^ 2 / 5 + v / 6 :=
    ge_of_tendsto hp (Filter.Eventually.of_forall fun C => by
      unfold feasibleProxyMSE maskMean
      exact div_nonneg (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        (by positivity))
  exact feasibleMSE_tendsto_of_proxy hK hr hp0 hp

#print axioms feasibleMSE_fixed_limit_le_one

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

def feasibleLowerProfile (D : ℕ) (b d v : ℝ) : ℝ :=
  b ^ 2 * (hitMoment D 2 - 2 * d * hitMoment D 3 + d ^ 2 * hitMoment D 4) +
    (b * hitMoment D 1 - b ^ 2 * hitMoment D 2) * v

theorem feasibleProxyMSE_lower {C K : ℕ} (hC : 0 < C) (hk : 1 < K)
    (s v : ℝ) (hv : v ≤ populationCorrection C K s) :
    feasibleLowerProfile (min C K) ((min C K : ℕ) / (K : ℝ))
      ((min C K : ℕ) / (C : ℝ)) v ≤ feasibleProxyMSE C K s := by
  let D := min C K
  let b : ℝ := (D : ℝ) / K
  let d : ℝ := (D : ℝ) / C
  let a := normalizedTotal C K s
  have hD : 0 < D := by dsimp [D]; omega
  have ha : 1 ≤ a := by
    have he : normalizedTotal C K s = normalizedTotal D K s := by
      simp only [normalizedTotal, normalizedWeight, D, min_assoc, min_self]
    rw [show a = normalizedTotal C K s from rfl, he]
    exact normalizedTotal_ge_one hD (min_le_right C K) s
  have hd : d ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast min_le_left C K) (by positivity)
  have hb : b ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast min_le_right C K) (by positivity)
  have hn (p : ℕ) := hitMoment_nonneg D p
  have h23 : hitMoment D 3 ≤ hitMoment D 2 := hitMoment_antitone D (by decide)
  have h12 : hitMoment D 2 ≤ hitMoment D 1 := hitMoment_antitone D (by decide)
  have hco : 0 ≤ (a + 1) * hitMoment D 2 - 2 * d * hitMoment D 3 := by
    have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ a + 1 by linarith) (hn 2)
    have h₃ := mul_le_mul_of_nonneg_right hd (hn 3)
    linarith
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hvar : 0 ≤ b * hitMoment D 1 - b ^ 2 * hitMoment D 2 := by
    have h := (mul_le_mul_of_nonneg_right hb (hn 2)).trans (by simpa using h12)
    have hh := mul_nonneg hb0 (sub_nonneg.mpr h)
    nlinarith only [hh]
  have h₁ := mul_nonneg (sq_nonneg b) (mul_nonneg (sub_nonneg.mpr ha) hco)
  have h₂ := mul_nonneg hvar (sub_nonneg.mpr hv)
  rw [feasibleProxyMSE_closed hC hk s]
  change feasibleLowerProfile D b d v ≤
    b ^ 2 * (a ^ 2 * hitMoment D 2 - 2 * d * a * hitMoment D 3 + d ^ 2 * hitMoment D 4) +
      (b * hitMoment D 1 - b ^ 2 * hitMoment D 2) * populationCorrection C K s
  unfold feasibleLowerProfile
  nlinarith only [h₁, h₂]

theorem feasibleLowerProfile_limit {K : ℕ → ℕ} {κ v : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => feasibleLowerProfile (min C (K C))
      ((min C (K C) : ℕ) / (K C : ℝ)) ((min C (K C) : ℕ) / (C : ℝ)) v) atTop
      (𝓝 (1 / 3 - κ / 2 + κ ^ 2 / 5 + v / 6)) := by
  obtain ⟨hd, hb, _, hD⟩ := feasible_cutoff_ratios hκ hr
  rw [min_eq_right hκ1] at hd
  have hb1 : (1 : ℝ) ≤ 1 / κ := (le_div_iff₀ hκ).mpr (by simpa using hκ1)
  rw [min_eq_left hb1] at hb
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hitMoment_limits
  have h := ((hb.pow 2).mul (((hm2.comp hD).sub
    ((hd.const_mul 2).mul (hm3.comp hD))).add ((hd.pow 2).mul (hm4.comp hD)))).add
      (((hb.mul (hm1.comp hD)).sub ((hb.pow 2).mul (hm2.comp hD))).mul_const v)
  have he : (1 : ℝ) ^ 2 * (1 / 3 - 2 * κ * (1 / 4) + κ ^ 2 * (1 / 5)) +
      (1 * (1 / 2) - 1 ^ 2 * (1 / 3)) * v =
      1 / 3 - κ / 2 + κ ^ 2 / 5 + v / 6 := by ring
  rw [he] at h
  exact h

end
end NRRGProportionalCutoff

namespace NRRGProportionalCutoff
noncomputable section

theorem eventual_feasibleMSE_lower {K : ℕ → ℕ} {κ L T : ℝ}
    (hκ : 0 < κ) (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (hTL : T < L) (P : ℝ → Prop) (profile : ℕ → ℝ)
    (hlim : Tendsto profile atTop (𝓝 L))
    (hlo : ∀ᶠ C in atTop, ∀ s, P s → profile C ≤ feasibleProxyMSE C (K C) s) :
    ∀ᶠ C in atTop, ∀ s, P s → T ≤ feasibleMSE C (K C) s := by
  obtain ⟨_, _, hK, _⟩ := feasible_cutoff_ratios hκ hr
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
  filter_upwards [hlo, hL, hB, eventually_ge_atTop (1 : ℕ),
    hK.eventually (eventually_ge_atTop (2 : ℕ))] with C hlo hL hB hc hk
  intro s hs
  have hp := hlo s hs
  rw [Real.dist_eq] at hL
  rw [Real.dist_eq, sub_zero] at hB
  have hE := (lt_div_iff₀ (show 0 < 1 + η⁻¹ by positivity)).mp (abs_lt.mp hB).2
  have hf := (feasibleMSE_proxy_sandwich hc hk s η hη).2
  by_contra! ht
  have hmul := mul_lt_mul_of_pos_left ht (show 0 < 1 + η by positivity)
  have hd' : L - T = 4 * δ := by dsimp [δ]; ring
  nlinarith [(abs_lt.mp hL).1]

def feasibleRiskFloor (κ : ℝ) : ℝ := 1 / 3 - κ / 2 + κ ^ 2 / 5

theorem feasibleMSE_uniform_floor {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in atTop, ∀ s : ℝ, feasibleRiskFloor κ - ε ≤ feasibleMSE C (K C) s := by
  obtain ⟨_, _, hK, _⟩ := feasible_cutoff_ratios hκ hr
  have ht : feasibleRiskFloor κ - ε < feasibleRiskFloor κ := by linarith
  have hlim := feasibleLowerProfile_limit (v := 0) hκ hκ1 hr
  simp only [zero_div, add_zero] at hlim
  have h := eventual_feasibleMSE_lower hκ hr ht (fun _ => True) _ hlim (by
    filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_atTop.1 hK 2] with C hc hk
    intro s _
    exact feasibleProxyMSE_lower hc hk s 0 (populationCorrection_nonneg hk s))
  exact h.mono fun C h s => h s trivial

theorem feasibleMSE_uniform_gap_above_one {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    {a : ℝ} (ha : 1 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ C in atTop, ∀ s : ℝ, a ≤ s →
      feasibleRiskFloor κ + δ ≤ feasibleMSE C (K C) s := by
  obtain ⟨_, _, hK, _⟩ := feasible_cutoff_ratios hκ hr
  let v := (1 / realZeta a) ^ 2 / 2
  have hv : 0 < v := by
    have hz := realZeta_pos ha
    dsimp [v]
    positivity
  have ht : feasibleRiskFloor κ + v / 12 < feasibleRiskFloor κ + v / 6 := by linarith
  have hlarge := tendsto_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK)
    (2 * realZeta a ^ 4)
  refine ⟨v / 12, by positivity, ?_⟩
  apply eventual_feasibleMSE_lower hκ hr ht (fun s => a ≤ s) _
    (feasibleLowerProfile_limit hκ hκ1 hr)
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_atTop.1 hK 2, hlarge]
    with C hc hk hlarge
  intro s hs
  exact feasibleProxyMSE_lower hc hk s v
    (populationCorrection_uniform_lower hc hk ha hs hlarge)

/-- Optimal values converge, and every minimizing exponent is eventually at most 1 + ε. -/
theorem feasibleMSE_argmin_le_one {K : ℕ → ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ))
    (sstar : ℕ → ℝ)
    (hmin : ∀ᶠ C in atTop, ∀ s, 0 ≤ s → feasibleMSE C (K C) (sstar C) ≤
      feasibleMSE C (K C) s) :
    Tendsto (fun C => feasibleMSE C (K C) (sstar C)) atTop (𝓝 (feasibleRiskFloor κ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ C in atTop, sstar C < 1 + ε := by
  have hbase := feasibleMSE_fixed_limit_le_one hκ hκ1 (s := 0) le_rfl hr
  simp only [zero_le_one, ite_true, zero_div, add_zero] at hbase
  change Tendsto (fun C => feasibleMSE C (K C) 0) atTop (𝓝 (feasibleRiskFloor κ)) at hbase
  constructor
  · apply Metric.tendsto_nhds.2
    intro ε hε
    have hup := Metric.tendsto_nhds.1 hbase ε hε
    have hlo := feasibleMSE_uniform_floor hκ hκ1 hr (show 0 < ε / 2 by positivity)
    filter_upwards [hup, hlo, hmin] with C hu hl hm
    rw [Real.dist_eq] at hu ⊢
    have hh := hm 0 le_rfl
    have hh' := hl (sstar C)
    exact abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hu).2]⟩
  · intro ε hε
    obtain ⟨δ, hδ, hgap⟩ := feasibleMSE_uniform_gap_above_one hκ hκ1 hr
      (show 1 < 1 + ε by linarith)
    have hup := Metric.tendsto_nhds.1 hbase δ hδ
    filter_upwards [hup, hgap, hmin] with C hu hg hm
    by_contra! hfar
    rw [Real.dist_eq] at hu
    have hh := hg (sstar C) hfar
    have hh' := hm 0 le_rfl
    linarith [(abs_lt.mp hu).2]

#print axioms feasibleMSE_uniform_gap_above_one
#print axioms feasibleMSE_argmin_le_one

end
end NRRGProportionalCutoff
