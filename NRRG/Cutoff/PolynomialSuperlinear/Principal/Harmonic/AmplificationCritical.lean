import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.AmplificationSubcritical

/-! # Amplification Critical -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact logarithmic decomposition of the rounded polynomial cutoff. -/
theorem principal_polynomial_cutoff_log_normalization
    (p : ℝ) (C : ℕ) (hC : 2 ≤ C) :
    Real.log (Nat.ceil ((C : ℝ) ^ p) : ℝ) / Real.log (C : ℝ) =
      p + Real.log ((Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p) /
        Real.log (C : ℝ) := by
  have hc : 1 < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  have hc0 : 0 < (C : ℝ) := by linarith
  have hk : 0 < (Nat.ceil ((C : ℝ) ^ p) : ℝ) :=
    (Real.rpow_pos_of_pos hc0 p).trans_le (Nat.le_ceil _)
  rw [Real.log_div (ne_of_gt hk) (ne_of_gt (Real.rpow_pos_of_pos hc0 p)),
    Real.log_rpow hc0]
  field_simp [ne_of_gt (Real.log_pos hc)]; ring

/-- Logarithmic scaling preserves the polynomial exponent. -/
theorem principal_polynomial_cutoff_log_ratio_tendsto
    (p : ℝ) (hp : 0 < p) :
    Tendsto (fun C : ℕ => Real.log (Nat.ceil ((C : ℝ) ^ p) : ℝ) /
      Real.log (C : ℝ)) atTop (𝓝 p) := by
  have hcont : ContinuousAt Real.log (1 : ℝ) := Real.continuousAt_log (by norm_num)
  have hl : Tendsto (fun C : ℕ => Real.log
      ((Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      hcont.tendsto.comp (polynomial_cutoff_ratio_tendsto_one p hp)
  have hm := hl.mul principal_harmonic_inverse_log_tendsto_zero
  have hlim := hm.const_add p
  simp only [zero_mul, add_zero] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
  rw [principal_polynomial_cutoff_log_normalization p C hC]
  ring

/-- Exact factorization of the critical harmonic amplification. -/
theorem principal_harmonic_amplification_critical_normalization
    (C K : ℕ) (hC : 2 ≤ C) (hK : 2 ≤ K) :
    (harmonic K 1 / Real.log (K : ℝ)) /
      (harmonic C 1 / Real.log (C : ℝ)) *
      (Real.log (K : ℝ) / Real.log (C : ℝ)) =
      harmonic K 1 / harmonic C 1 := by
  have hc : 1 < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  have hk : 1 < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hh := principal_harmonic_pos C 1 (show 1 ≤ C by omega)
  field_simp [ne_of_gt (Real.log_pos hc), ne_of_gt (Real.log_pos hk), ne_of_gt hh]

/-- Exact critical harmonic amplification under positive polynomial cutoffs. -/
theorem principal_harmonic_amplification_critical_asymptotic
    (p : ℝ) (hp : 0 < p) :
    Tendsto (fun C : ℕ => harmonic (Nat.ceil ((C : ℝ) ^ p)) 1 /
      harmonic C 1) atTop (𝓝 p) := by
  have hk := principal_polynomial_cutoff_tendsto_atTop p hp
  have hn := principal_harmonic_critical_asymptotic.comp hk
  have hq := hn.div principal_harmonic_critical_asymptotic (by norm_num : (1 : ℝ) ≠ 0)
  have hlim := hq.mul (principal_polynomial_cutoff_log_ratio_tendsto p hp)
  simp only [div_one, one_mul] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ), (tendsto_atTop.1 hk) 2] with C hC hK
  exact principal_harmonic_amplification_critical_normalization C _ hC hK

end
end NRRGProportionalCutoff
