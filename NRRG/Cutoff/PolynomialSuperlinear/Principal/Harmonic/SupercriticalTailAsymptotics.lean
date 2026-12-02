import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.InfiniteTailBounds

/-! # Supercritical Tail Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Cancellation of the two complementary real powers. -/
theorem principal_supercritical_power_cancel (s x : ℝ) (hx : 0 < x) :
    x ^ (s - 1) * x ^ (1 - s) = 1 := by
  rw [← Real.rpow_add hx]
  rw [show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero]

/-- Quantitative normalized bounds for the infinite harmonic tail. -/
theorem principal_harmonic_supercritical_tail_normalized_bounds
    (s : ℝ) (hs : 1 < s) (K : ℕ) (hK : 1 ≤ K) :
    (1 + 1 / (K : ℝ)) ^ (1 - s) / (s - 1) ≤
      (K : ℝ) ^ (s - 1) * ((⨆ N : ℕ, harmonic N s) - harmonic K s) ∧
    (K : ℝ) ^ (s - 1) * ((⨆ N : ℕ, harmonic N s) - harmonic K s) ≤
      1 / (s - 1) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hp : 0 ≤ (K : ℝ) ^ (s - 1) := by positivity
  have hc := principal_supercritical_power_cancel s (K : ℝ) hk
  have hb := principal_harmonic_supercritical_infinite_tail_bounds s hs K hK
  have he : ((K + 1 : ℕ) : ℝ) = (K : ℝ) * (1 + 1 / (K : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hk]
  have hr : (K : ℝ) ^ (s - 1) * ((K + 1 : ℕ) : ℝ) ^ (1 - s) =
      (1 + 1 / (K : ℝ)) ^ (1 - s) := by
    rw [he, Real.mul_rpow hk.le (by positivity : 0 ≤ 1 + 1 / (K : ℝ)), ← mul_assoc, hc, one_mul]
  constructor
  · have h := mul_le_mul_of_nonneg_left hb.1 hp
    rw [← mul_div_assoc, hr] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left hb.2 hp
    rw [← mul_div_assoc, hc] at h
    exact h

/-- The shifted relative cutoff power converges to one. -/
theorem principal_harmonic_relative_cutoff_power_tendsto_one (s : ℝ) :
    Tendsto (fun K : ℕ => (1 + 1 / (K : ℝ)) ^ (1 - s)) atTop (𝓝 1) := by
  have hz : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop))
  have hb : Tendsto (fun K : ℕ => 1 + 1 / (K : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hz :
      Tendsto (fun K : ℕ => (1 : ℝ) + 1 / (K : ℝ)) atTop (𝓝 (1 + 0)))
  have hc : ContinuousAt (fun x : ℝ => x ^ (1 - s)) 1 :=
    continuousAt_id.rpow continuousAt_const (Or.inl (by norm_num))
  simpa [Function.comp_def] using hc.tendsto.comp hb

/-- Exact supercritical harmonic tail asymptotic constant. -/
theorem principal_harmonic_supercritical_tail_asymptotic
    (s : ℝ) (hs : 1 < s) :
    Tendsto (fun K : ℕ => (K : ℝ) ^ (s - 1) *
      ((⨆ N : ℕ, harmonic N s) - harmonic K s)) atTop (𝓝 (1 / (s - 1))) := by
  have hl := (principal_harmonic_relative_cutoff_power_tendsto_one s).div_const (s - 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    exact (principal_harmonic_supercritical_tail_normalized_bounds s hs K hK).1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    exact (principal_harmonic_supercritical_tail_normalized_bounds s hs K hK).2

end
end NRRGProportionalCutoff
