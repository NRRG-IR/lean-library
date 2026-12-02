import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.SupercanonicalIntermediateDivergence

/-! # Critical Logarithmic Divergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Every positive polynomial power dominates the squared logarithm. -/
theorem principal_power_div_log_sq_tendsto_atTop (a : ℝ) (ha : 0 < a) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ a / Real.log (C : ℝ) ^ 2)
      atTop atTop := by
  let b : ℝ := a / 4
  have hb : 0 < b := by dsimp [b]; linarith
  have hg : Tendsto (fun C : ℕ => (C : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < a / 2 by linarith)).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun _ : ℕ => b ^ 2) atTop (𝓝 (b ^ 2)) := tendsto_const_nhds
  have hm := principal_positive_limit_mul_divergent _ _ (b ^ 2) (pow_pos hb 2) hf hg
  apply principal_divergence_of_eventually_le _ _ hm
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
  have hc1 : 1 < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  have hc : 0 < (C : ℝ) := by linarith
  have hl := Real.log_pos hc1
  have hr := Real.rpow_pos_of_pos hc b
  have hlog := Real.log_le_sub_one_of_pos hr
  rw [Real.log_rpow hc] at hlog
  have hle : b * Real.log (C : ℝ) ≤ (C : ℝ) ^ b := by linarith
  have hsq : (b * Real.log (C : ℝ)) ^ 2 ≤ ((C : ℝ) ^ b) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ (C : ℝ) ^ b + b * Real.log (C : ℝ) by positivity)]
  apply (le_div_iff₀ (pow_pos hl 2)).2
  calc
    (C : ℝ) ^ (a / 2) * b ^ 2 * Real.log (C : ℝ) ^ 2 =
        (C : ℝ) ^ (a / 2) * (b * Real.log (C : ℝ)) ^ 2 := by ring
    _ ≤ (C : ℝ) ^ (a / 2) * ((C : ℝ) ^ b) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hc.le _)
    _ = (C : ℝ) ^ a := by
      rw [pow_two, ← Real.rpow_add hc, ← Real.rpow_add hc]
      congr 1
      dsimp [b]
      ring

/-- Strictly positive excess exponent at and beyond second criticality. -/
theorem principal_second_critical_excess_pos (p : ℝ) (hp : 1 < p) :
    0 < 1 - 1 / p := by
  have he := (principal_canonical_equilibrium_decay p hp).2
  have hr := (principal_canonical_equilibrium_range p hp).2
  linarith

/-- Divergence of the canonically normalized diagonal at s = 1. -/
theorem principal_second_critical_diagonal_divergence (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialPrincipalDiagonal p (fun _ => 1)) atTop atTop := by
  have hf := principal_diagonal_second_critical_asymptotic p hp
  have hg := principal_power_div_log_sq_tendsto_atTop (1 - 1 / p)
    (principal_second_critical_excess_pos p hp)
  have hz := principal_concentration_realZeta_one_le 2 (by norm_num)
  have hm := principal_positive_limit_mul_divergent _ _ (realZeta 2 / 2)
    (by linarith) hf hg
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
  have hc1 : 1 < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  have hc : 0 < (C : ℝ) := by linarith
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  let A : ℝ := (C : ℝ) / (2 * (K : ℝ)) -
    (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))
  change (C : ℝ) ^ (1 - 1 / p) / Real.log (C : ℝ) ^ 2 *
      (((C : ℝ) ^ (p - 1) * Real.log (C : ℝ) ^ 2) *
        (A * (harmonic K 2 / harmonic C 1 ^ 2))) =
    (C : ℝ) ^ (p - 1 / p) * (A * harmonic K (2 * 1)) / harmonic C 1 ^ 2
  have he : (1 - 1 / p) + (p - 1) = p - 1 / p := by ring
  simp only [mul_one]
  have hpow : (C : ℝ) ^ (1 - 1 / p) * (C : ℝ) ^ (p - 1) =
      (C : ℝ) ^ (p - 1 / p) := by rw [← Real.rpow_add hc, he]
  rw [← hpow]
  field_simp [ne_of_gt (Real.log_pos hc1)]

/-- The original normalized benchmark moment diverges at s = 1. -/
theorem principal_second_critical_moment_divergence (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => 1)) atTop atTop := by
  apply principal_divergence_of_eventually_le
    (polynomialPrincipalDiagonal p (fun _ => 1)) _
    (principal_second_critical_diagonal_divergence p hp)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with C hC
  exact (polynomialPrincipal_components_le_moment p hp (fun _ => 1) C hC).1

end
end NRRGProportionalCutoff
