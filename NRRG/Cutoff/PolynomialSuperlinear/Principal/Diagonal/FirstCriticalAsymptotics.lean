import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.SubcriticalAsymptotics

/-! # First Critical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Critical harmonic growth at the polynomial cutoff, measured in log capacity. -/
theorem principal_polynomial_cutoff_critical_harmonic_log_asymptotic
    (p : ℝ) (hp : 0 < p) :
    Tendsto (fun C : ℕ => harmonic (Nat.ceil ((C : ℝ) ^ p)) 1 /
      Real.log (C : ℝ)) atTop (𝓝 p) := by
  have hk := principal_polynomial_cutoff_tendsto_atTop p hp
  have hn := principal_harmonic_critical_asymptotic.comp hk
  have hm := hn.mul (principal_polynomial_cutoff_log_ratio_tendsto p hp)
  simp only [one_mul] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (2 : ℕ), (tendsto_atTop.1 hk) 2] with C hC hK
  have hkr : 1 < (Nat.ceil ((C : ℝ) ^ p) : ℝ) := by
    exact_mod_cast (show 1 < Nat.ceil ((C : ℝ) ^ p) by omega)
  change (harmonic (Nat.ceil ((C : ℝ) ^ p)) 1 /
    Real.log (Nat.ceil ((C : ℝ) ^ p) : ℝ)) *
      (Real.log (Nat.ceil ((C : ℝ) ^ p) : ℝ) / Real.log (C : ℝ)) = _
  have hcr : 1 < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  field_simp [ne_of_gt (Real.log_pos hkr), ne_of_gt (Real.log_pos hcr)]

/-- Exact first-critical diagonal normalization. -/
theorem principal_diagonal_first_critical_normalization
    (p : ℝ) (C : ℕ) (hC : 2 ≤ C) :
    let K := Nat.ceil ((C : ℝ) ^ p)
    (principalDiagonalPolynomialCoeff p C / (C : ℝ) ^ (1 - p)) *
      (harmonic K 1 / Real.log (C : ℝ)) /
      (harmonic C (1 / 2) / (C : ℝ) ^ (1 - 1 / 2 : ℝ)) ^ 2 =
    ((C : ℝ) ^ p / Real.log (C : ℝ)) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic K (2 * (1 / 2)) / harmonic C (1 / 2) ^ 2)) := by
  dsimp only
  have hc1 : 1 < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  have hc : 0 < (C : ℝ) := by linarith
  have hh := principal_harmonic_pos C (1 / 2) (show 1 ≤ C by omega)
  have he : ((C : ℝ) ^ (1 - 1 / 2 : ℝ)) ^ 2 =
      (C : ℝ) ^ p * (C : ℝ) ^ (1 - p) := by
    rw [pow_two, ← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1; ring
  have htwo : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [htwo, div_pow, he]
  generalize principalDiagonalPolynomialCoeff p C = a
  field_simp [ne_of_gt hh, ne_of_gt (Real.log_pos hc1),
    ne_of_gt (Real.rpow_pos_of_pos hc p),
    ne_of_gt (Real.rpow_pos_of_pos hc (1 - p))]

/-- Exact logarithmic diagonal asymptotics at s = 1/2. -/
theorem principal_diagonal_first_critical_asymptotic
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => ((C : ℝ) ^ p / Real.log (C : ℝ)) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * (1 / 2)) /
          harmonic C (1 / 2) ^ 2))) atTop (𝓝 (p / 8)) := by
  have ha : Tendsto (fun C : ℕ => principalDiagonalPolynomialCoeff p C /
      (C : ℝ) ^ (1 - p)) atTop (𝓝 (1 / 2)) := by
    simpa only [principalDiagonalPolynomialCoeff] using
      polynomial_diagonal_pure_power_tendsto_half p hp
  have hn := principal_polynomial_cutoff_critical_harmonic_log_asymptotic p (by linarith)
  have hd := principal_harmonic_subcritical_asymptotic (1 / 2) (by norm_num) (by norm_num)
  have hne : (1 / (1 - 1 / 2 : ℝ)) ^ 2 ≠ 0 := by norm_num
  have hm := (ha.mul hn).div (hd.pow 2) hne
  have he : (1 / 2 : ℝ) * p / (1 / (1 - 1 / 2 : ℝ)) ^ 2 = p / 8 := by ring
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
  exact principal_diagonal_first_critical_normalization p C hC

end
end NRRGProportionalCutoff
