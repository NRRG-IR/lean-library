import NRRG.Cutoff.Proportional.AsymptoticOptimality

/-! Joint superpolynomial cutoff growth: polynomial domination and vanishing density. -/
open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The effective polynomial degree of an arbitrary cutoff trajectory. -/
def cutoffEffectiveDegree (K : ℕ → ℕ) (C : ℕ) : ℝ :=
  Real.log (K C : ℝ) / Real.log (C : ℝ)

/-- Joint superpolynomial growth, with eventual positivity of the cutoff. -/
def SuperpolynomialCutoff (K : ℕ → ℕ) : Prop :=
  (∀ᶠ C in atTop, 0 < K C) ∧
    Tendsto (cutoffEffectiveDegree K) atTop atTop

/-- Every fixed real power is eventually dominated by the cutoff. -/
theorem superpolynomial_cutoff_eventually_ge_power
    {K : ℕ → ℕ} (hK : SuperpolynomialCutoff K) (p : ℝ) :
    ∀ᶠ C : ℕ in atTop, (C : ℝ) ^ p ≤ (K C : ℝ) := by
  filter_upwards [hK.1, (tendsto_atTop.1 hK.2) p,
    eventually_ge_atTop (2 : ℕ)] with C hk hd hC
  have hc : (1 : ℝ) < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  have hk' : (0 : ℝ) < (K C : ℝ) := by exact_mod_cast hk
  have hl : 0 < Real.log (C : ℝ) := Real.log_pos hc
  change p ≤ Real.log (K C : ℝ) / Real.log (C : ℝ) at hd
  have hm := (le_div_iff₀ hl).1 hd
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < C)]
  rw [← Real.exp_log hk']
  apply Real.exp_le_exp.mpr
  linarith

/-- Superpolynomial cutoffs are eventually feasible. -/
theorem superpolynomial_cutoff_eventually_feasible
    {K : ℕ → ℕ} (hK : SuperpolynomialCutoff K) :
    ∀ᶠ C : ℕ in atTop, C ≤ K C := by
  filter_upwards [superpolynomial_cutoff_eventually_ge_power hK 1] with C hC
  rw [Real.rpow_one] at hC
  exact_mod_cast hC

/-- Every fixed polynomial scale divided by the cutoff vanishes. -/
theorem superpolynomial_power_div_cutoff_tendsto_zero
    {K : ℕ → ℕ} (hK : SuperpolynomialCutoff K) (a : ℝ) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ a / (K C : ℝ)) atTop (𝓝 0) := by
  apply Filter.Tendsto.squeeze' tendsto_const_nhds
    (polynomial_cutoff_inverse_power_tendsto_zero 1 (by norm_num))
  · filter_upwards with C
    positivity
  · filter_upwards [superpolynomial_cutoff_eventually_ge_power hK (a + 1),
      eventually_ge_atTop (2 : ℕ)] with C hC hc
    have hc' : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
    have hp : 0 < (C : ℝ) ^ (a + 1) := Real.rpow_pos_of_pos hc' _
    calc
      (C : ℝ) ^ a / (K C : ℝ) ≤ (C : ℝ) ^ a / (C : ℝ) ^ (a + 1) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hc'.le _) hp hC
      _ = 1 / (C : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_add hc']
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hc' a),
          ne_of_gt (Real.rpow_pos_of_pos hc' (1 : ℝ))]

/-- Sampling density tends to zero faster than any fixed polynomial scale. -/
theorem superpolynomial_sampling_density_tendsto_zero
    {K : ℕ → ℕ} (hK : SuperpolynomialCutoff K) :
    Tendsto (fun C : ℕ => (C : ℝ) / (K C : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using superpolynomial_power_div_cutoff_tendsto_zero hK 1

/-- Every fixed polynomial scale is negligible relative to the cutoff. -/
theorem superpolynomial_cutoff_div_power_tendsto_atTop
    {K : ℕ → ℕ} (hK : SuperpolynomialCutoff K) (a : ℝ) :
    Tendsto (fun C : ℕ => (K C : ℝ) / (C : ℝ) ^ a) atTop atTop := by
  apply principal_divergence_of_eventually_le (fun C : ℕ => (C : ℝ) ^ (1 : ℝ)) _
    (polynomial_cutoff_power_tendsto_atTop 1 (by norm_num))
  filter_upwards [superpolynomial_cutoff_eventually_ge_power hK (a + 1),
    eventually_ge_atTop (2 : ℕ)] with C hC hc
  have hc' : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hc' a)).2
  rw [Real.rpow_add hc'] at hC
  simpa only [mul_comm] using hC

end
end NRRGProportionalCutoff
