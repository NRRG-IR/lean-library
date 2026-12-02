import NRRG.Calibration.Feasible.Uniform.MovingPowerBounds

/-! Collection I — Phase III.3B.2: moving harmonic weight limits. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Transfer the moving integral approximation to the harmonic amplitude. -/
theorem movingAmplitude_tendsto_of_ratio_power
    {K : ℕ → ℕ} {p : ℕ → ℝ} {a : ℝ}
    (hK : ∀ᶠ C in atTop, 0 < K C)
    (hp : ∀ᶠ C in atTop, 0 < p C)
    (hsmallC : Tendsto (fun C : ℕ => (p C + 1) / (C : ℝ)) atTop (𝓝 0))
    (hsmallK : Tendsto (fun C => (p C + 1) / (K C : ℝ)) atTop (𝓝 0))
    (ha : Tendsto (fun C => ((K C : ℝ) / (C : ℝ)) ^ (p C + 1)) atTop (𝓝 a)) :
    Tendsto (fun C => feasibleFullTotal C (K C) (-p C)) atTop (𝓝 a) := by
  have hC : ∀ᶠ C : ℕ in atTop, 0 < C := eventually_ge_atTop 1
  have hn := movingPowerSum_scaled_tendsto hK hp hsmallK
  have hd := movingPowerSum_scaled_tendsto (N := id) hC hp hsmallC
  have ht := (hn.div hd (by norm_num : (1 : ℝ) ≠ 0)).mul ha
  simp only [div_one, one_mul] at ht
  apply ht.congr'
  filter_upwards [hC, hK, hp] with C hc hk hpos
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hc
  have hk' : 0 < (K C : ℝ) := by exact_mod_cast hk
  have hpc : p C + 1 ≠ 0 := by positivity
  have hpowC : 0 < (C : ℝ) ^ (p C + 1) := Real.rpow_pos_of_pos hc' _
  have hpowK : 0 < (K C : ℝ) ^ (p C + 1) := Real.rpow_pos_of_pos hk' _
  have hs := (powerSum_pos hc (-p C)).ne'
  change (powerSum (K C) (-p C) / ((K C : ℝ) ^ (p C + 1) / (p C + 1))) /
    (powerSum C (-p C) / ((C : ℝ) ^ (p C + 1) / (p C + 1))) *
    ((K C : ℝ) / (C : ℝ)) ^ (p C + 1) = feasibleFullTotal C (K C) (-p C)
  rw [feasibleFullTotal_eq, harmonic_eq_powerSum, harmonic_eq_powerSum,
    Real.div_rpow hk'.le hc'.le]
  field_simp [hpc, hpowC.ne', hpowK.ne', hs]

/-- Squared harmonic mass is bounded by the largest full-window weight. -/
theorem movingSquareMass_le {C K : ℕ} (hc : 0 < C) (hk : K ≤ C)
    {p : ℝ} (hp : 0 < p) :
    feasibleFullSquareMass C K (-p) ≤ (p + 1) / (C : ℝ) := by
  have hc' : 0 < (C : ℝ) := by exact_mod_cast hc
  have hs := powerSum_pos hc (-p)
  have hsum : powerSum K (2 * (-p)) ≤ (C : ℝ) ^ p * powerSum C (-p) := by
    unfold powerSum
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range K, (C : ℝ) ^ p * ((i : ℝ) + 1) ^ (-(-p)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : (i : ℝ) + 1 ≤ (C : ℝ) := by
          exact_mod_cast (show i + 1 ≤ C from (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hk)
        have hx : 0 < (i : ℝ) + 1 := by positivity
        rw [show -(2 * -p) = p + p by ring, Real.rpow_add hx, neg_neg]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hi' hp.le) (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun _ _ _ => by positivity)
  rw [feasibleFullSquareMass_eq, harmonic_eq_powerSum, harmonic_eq_powerSum]
  calc
    _ ≤ (C : ℝ) ^ p / powerSum C (-p) := by
      apply (div_le_iff₀ (show 0 < powerSum C (-p) ^ 2 by positivity)).2
      convert hsum using 1
      field_simp [hs.ne']
    _ ≤ (p + 1) / (C : ℝ) := by
      apply (div_le_iff₀ hs).2
      have hl := (movingPowerSum_bounds C hp).1
      have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ (p + 1) / (C : ℝ) by positivity)
      calc
        (C : ℝ) ^ p = (p + 1) / (C : ℝ) * ((C : ℝ) ^ (p + 1) / (p + 1)) := by
          rw [Real.rpow_add hc', Real.rpow_one]
          field_simp [hc'.ne', show p + 1 ≠ 0 by positivity]
        _ ≤ _ := hm

/-- Sublinear positive powers eliminate squared harmonic concentration. -/
theorem movingSquareMass_tendsto_zero {K : ℕ → ℕ} {p : ℕ → ℝ}
    (hk : ∀ᶠ C in atTop, K C ≤ C)
    (hp : ∀ᶠ C in atTop, 0 < p C)
    (hr : Tendsto (fun C : ℕ => (p C + 1) / (C : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun C => feasibleFullSquareMass C (K C) (-p C)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hk, hp, eventually_ge_atTop (1 : ℕ),
      Metric.tendsto_nhds.1 hr ε hε] with C hkc hpos hc he
  have hu := movingSquareMass_le hc hkc hpos
  have hl : 0 ≤ feasibleFullSquareMass C (K C) (-p C) := by
    unfold feasibleFullSquareMass
    positivity
  rw [Real.dist_eq, sub_zero] at he ⊢
  rw [abs_of_nonneg hl]
  exact hu.trans_lt (abs_lt.mp he).2

end
end NRRGProportionalCutoff
