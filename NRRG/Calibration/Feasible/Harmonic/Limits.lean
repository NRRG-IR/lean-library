import NRRG.Calibration.Feasible.Core.ScoreMoments

/-! Fixed-degree harmonic transfer for every positive proportional cutoff ratio. -/
open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Increasing-power integral bounds, including negative reciprocal degrees. -/
theorem feasible_negative_power_bounds (n : ℕ) {s : ℝ} (hs : s < 0) :
    (n : ℝ) ^ (1 - s) / (1 - s) ≤ powerSum n s ∧
    powerSum n s ≤ (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) := by
  have hmono (a : ℝ) (ha : 0 ≤ a) :
      MonotoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc a (a + (n : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow (ha.trans hx.1) hxy (by linarith)
  have h0 : (∫ x in (0 : ℝ)..0 + (n : ℝ), x ^ (-s)) =
      (n : ℝ) ^ (1 - s) / (1 - s) := by
    rw [zero_add, integral_rpow (Or.inl (by linarith : -1 < -s))]
    rw [Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero]
    rw [add_comm (-s) 1, sub_eq_add_neg]
  have h1 : (∫ x in (1 : ℝ)..1 + (n : ℝ), x ^ (-s)) =
      (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < -s)), Real.one_rpow]
    simp only [sub_eq_add_neg, add_comm]
  constructor
  · rw [← h0]
    simpa [powerSum, add_comm, add_left_comm, add_assoc] using
      MonotoneOn.integral_le_sum (hmono 0 (by norm_num))
  · rw [← h1]
    simpa [powerSum, add_comm] using MonotoneOn.sum_le_integral (hmono 1 (by norm_num))

/-- Negative-degree harmonic growth with the shifted normalization. -/
theorem feasible_negative_power_scaled_limit {s : ℝ} (hs : s < 0) :
    Tendsto (fun n : ℕ => powerSum n s / ((n : ℝ) + 1) ^ (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
  have ht : 0 < 1 - s := by linarith
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hi) (by norm_num)
    simp only [add_zero, div_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    change 1 / (1 + (n : ℝ)⁻¹) = _
    field_simp [hn'.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
  have hl := (hratio.rpow_const (p := 1 - s) (Or.inl one_ne_zero)).div_const (1 - s)
  rw [Real.one_rpow] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards with n
    have hp : 0 < ((n : ℝ) + 1) ^ (1 - s) := Real.rpow_pos_of_pos (by positivity) _
    have h := div_le_div_of_nonneg_right (feasible_negative_power_bounds n hs).1 hp.le
    change ((n : ℝ) / ((n : ℝ) + 1)) ^ (1 - s) / (1 - s) ≤ _
    rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity : 0 ≤ (n : ℝ) + 1)]
    convert h using 1; ring
  · filter_upwards with n
    have hp : 0 < ((n : ℝ) + 1) ^ (1 - s) := Real.rpow_pos_of_pos (by positivity) _
    apply (div_le_div_of_nonneg_right (feasible_negative_power_bounds n hs).2 hp.le).trans
    apply (div_le_iff₀ hp).2
    apply (div_le_iff₀ ht).2
    calc
      ((n : ℝ) + 1) ^ (1 - s) - 1 ≤ ((n : ℝ) + 1) ^ (1 - s) := by linarith
      _ = (1 / (1 - s) * ((n : ℝ) + 1) ^ (1 - s)) * (1 - s) := by
        field_simp [ht.ne']

/-- The shifted harmonic asymptotic extends to all real degrees below one. -/
theorem feasible_power_scaled_limit {s : ℝ} (hs : s < 1) :
    Tendsto (fun n : ℕ => powerSum n s / ((n : ℝ) + 1) ^ (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
  by_cases h : 0 ≤ s
  · exact partialPower_scaled_limit h hs
  · exact feasible_negative_power_scaled_limit (lt_of_not_ge h)

/-- Harmonic mass transfer at every fixed real degree and positive ratio. -/
theorem feasible_harmonic_ratio_limit {K : ℕ → ℕ} {κ s : ℝ} (hκ : 0 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => harmonic (K C) s / harmonic C s) atTop
      (𝓝 (if s < 1 then κ ^ (1 - s) else 1)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  simp only [harmonic_eq_powerSum]
  by_cases hs : s < 1
  · rw [ite_eq_left hs]
    have h := feasible_power_scaled_limit hs
    have hz : (1 : ℝ) / (1 - s) ≠ 0 := one_div_ne_zero (sub_pos.mpr hs).ne'
    have hn := (h.comp hK).div h hz
    rw [div_self hz] at hn
    have hp := (shifted_cutoff_ratio hr).rpow_const (p := 1 - s) (Or.inl hκ.ne')
    have hh := hn.mul hp
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards with C
    simp only [Function.comp_apply, Pi.div_apply]
    have hA : 0 < (K C : ℝ) + 1 := by positivity
    have hB : 0 < (C : ℝ) + 1 := by positivity
    rw [Real.div_rpow hA.le hB.le]
    field_simp [(Real.rpow_pos_of_pos hA (1 - s)).ne',
      (Real.rpow_pos_of_pos hB (1 - s)).ne']
  · rw [ite_eq_right hs]
    rcases (le_of_not_gt hs).eq_or_lt with he | he
    · subst s
      exact partialPower_ratio_at_one hK hr hκ
    · exact powerSum_ratio_tendsto_one he hK

end
end NRRGProportionalCutoff
