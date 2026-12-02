import NRRG.Calibration.Feasible.Harmonic.Limits

/-! Fixed-degree concentration under full-capacity harmonic normalization. -/
open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Negative-degree concentration with identical numerator and denominator cutoffs. -/
theorem feasible_negative_squareMass_self_limit {s : ℝ} (hs : s < 0) :
    Tendsto (fun n : ℕ => powerSum n (2 * s) / (powerSum n s) ^ 2)
      atTop (𝓝 0) := by
  have h := feasible_power_scaled_limit (show s < 1 by linarith)
  have h2 := feasible_power_scaled_limit (show 2 * s < 1 by linarith)
  have hz : (1 : ℝ) / (1 - s) ≠ 0 := one_div_ne_zero (by linarith : 1 - s ≠ 0)
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh := (h2.div (h.pow 2) (pow_ne_zero 2 hz)).mul hi
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hx : 0 < (n : ℝ) + 1 := by positivity
  change (powerSum n (2 * s) / ((n : ℝ) + 1) ^ (1 - 2 * s)) /
    (powerSum n s / ((n : ℝ) + 1) ^ (1 - s)) ^ 2 * ((n : ℝ) + 1)⁻¹ = _
  have he : (((n : ℝ) + 1) ^ (1 - s)) ^ 2 =
      ((n : ℝ) + 1) ^ (1 - 2 * s) * ((n : ℝ) + 1) := by
    calc
      _ = ((n : ℝ) + 1) ^ ((1 - s) + (1 - s)) := by
        rw [Real.rpow_add hx, pow_two]
      _ = ((n : ℝ) + 1) ^ ((1 - 2 * s) + 1) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  rw [div_pow, he]
  field_simp [hx.ne', (Real.rpow_pos_of_pos hx (1 - 2 * s)).ne', (powerSum_pos hn s).ne']

/-- Full-capacity squared harmonic mass has a universal proportional limit. -/
theorem feasible_harmonic_squareMass_limit {K : ℕ → ℕ} {κ s : ℝ} (hκ : 0 < κ)
    (hr : Tendsto (fun C => (K C : ℝ) / (C : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun C => harmonic (K C) (2 * s) / (harmonic C s) ^ 2) atTop
      (𝓝 (if s ≤ 1 then 0 else realZeta (2 * s) / realZeta s ^ 2)) := by
  have hK := (feasible_cutoff_ratios hκ hr).2.2.1
  simp only [harmonic_eq_powerSum]
  by_cases hs : s ≤ 1
  · rw [ite_eq_left hs]
    by_cases hn : 0 ≤ s
    · have h := feasible_harmonic_ratio_limit (s := s) hκ hr
      simp only [harmonic_eq_powerSum] at h
      have hu := h.div_atTop (powerSum_tendsto_atTop_of_le_one hs)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
      · filter_upwards with C
        exact div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (sq_nonneg _)
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hc
        have hp := powerSum_pos hc s
        rw [pow_two, ← div_div]
        apply div_le_div_of_nonneg_right _ hp.le
        apply div_le_div_of_nonneg_right _ hp.le
        unfold powerSum
        apply Finset.sum_le_sum
        intro i _
        exact Real.rpow_le_rpow_of_exponent_le
          (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by linarith)
    · have h := (feasible_negative_squareMass_self_limit (lt_of_not_ge hn)).comp hK
      have ha := feasible_harmonic_ratio_limit (s := s) hκ hr
      simp only [harmonic_eq_powerSum] at ha
      have hh := h.mul (ha.pow 2)
      rw [zero_mul] at hh
      apply hh.congr'
      filter_upwards [hK.eventually (eventually_ge_atTop (1 : ℕ)),
        eventually_ge_atTop (1 : ℕ)] with C hk hc
      change powerSum (K C) (2 * s) / (powerSum (K C) s) ^ 2 *
        (powerSum (K C) s / powerSum C s) ^ 2 = _
      field_simp [(powerSum_pos hk s).ne', (powerSum_pos hc s).ne']
  · rw [ite_eq_right hs]
    exact squared_weight_mass_limit (lt_of_not_ge hs) hK

end
end NRRGProportionalCutoff
