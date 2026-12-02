import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.RatioConvergence

/-!
# Vanishing sampling density under a superlinear polynomial cutoff

When `p > 1`, the ratio of available relevant ranks `C` to the
polynomial cutoff `⌈C^p⌉` tends to zero.  This is the fundamental
small parameter in the diagonal and off-diagonal coefficients.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- The reciprocal polynomial gap tends to zero when the cutoff is superlinear. -/
theorem polynomial_superlinear_gap_inverse_tendsto_zero (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => 1 / (C : ℝ) ^ (p - 1)) atTop (nhds 0) := by
  exact polynomial_cutoff_inverse_power_tendsto_zero (p - 1) (by linarith)

/-- Under superlinear growth, the sampling density `C / ⌈C^p⌉` vanishes. -/
theorem polynomial_superlinear_sampling_density_tendsto_zero
    (p : ℝ) (hp : 1 < p) :
    Tendsto
      (fun C : ℕ => (C : ℝ) / (Nat.ceil ((C : ℝ) ^ p) : ℝ))
      atTop (nhds 0) := by
  apply Filter.Tendsto.squeeze' tendsto_const_nhds
    (polynomial_superlinear_gap_inverse_tendsto_zero p hp)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with C hC
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with C hC
    have hc : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hpow : 0 < (C : ℝ) ^ p := Real.rpow_pos_of_pos hc _
    have hceil : (C : ℝ) ^ p ≤ (Nat.ceil ((C : ℝ) ^ p) : ℝ) :=
      (polynomial_cutoff_real_sandwich p C).1
    have hbound : (C : ℝ) / (Nat.ceil ((C : ℝ) ^ p) : ℝ) ≤
        (C : ℝ) / (C : ℝ) ^ p := by
      exact div_le_div_of_nonneg_left (le_of_lt hc) hpow hceil
    have hid : (C : ℝ) / (C : ℝ) ^ p = 1 / (C : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub hc]
      rw [Real.rpow_one]
      field_simp [ne_of_gt hc, ne_of_gt hpow]
    rw [← hid]
    exact hbound

end
end NRRGProportionalCutoff
