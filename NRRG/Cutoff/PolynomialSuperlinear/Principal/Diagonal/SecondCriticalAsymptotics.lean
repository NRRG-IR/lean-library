import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.IntermediateAsymptotics

/-! # Second Critical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact second-critical diagonal normalization at positive logarithmic capacity. -/
theorem principal_diagonal_second_critical_normalization
    (p : ℝ) (C : ℕ) (hC : 2 ≤ C) :
    (principalDiagonalPolynomialCoeff p C / (C : ℝ) ^ (1 - p)) *
      harmonic (Nat.ceil ((C : ℝ) ^ p)) 2 /
      (harmonic C 1 / Real.log (C : ℝ)) ^ 2 =
    ((C : ℝ) ^ (p - 1) * Real.log (C : ℝ) ^ 2) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) 2 / harmonic C 1 ^ 2)) := by
  have hc1 : 1 < (C : ℝ) := by exact_mod_cast (show 1 < C by omega)
  have hc : 0 < (C : ℝ) := by linarith
  have hh := principal_harmonic_pos C 1 (show 1 ≤ C by omega)
  have he : (1 - p : ℝ) = -(p - 1) := by ring
  rw [he, Real.rpow_neg hc.le, div_pow]
  generalize principalDiagonalPolynomialCoeff p C = a
  field_simp [ne_of_gt hh, ne_of_gt (Real.log_pos hc1),
    ne_of_gt (Real.rpow_pos_of_pos hc (p - 1))]

/-- Exact logarithmic diagonal asymptotics at s = 1. -/
theorem principal_diagonal_second_critical_asymptotic
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => ((C : ℝ) ^ (p - 1) * Real.log (C : ℝ) ^ 2) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) 2 / harmonic C 1 ^ 2)))
      atTop (𝓝 (realZeta 2 / 2)) := by
  have ha : Tendsto (fun C : ℕ => principalDiagonalPolynomialCoeff p C /
      (C : ℝ) ^ (1 - p)) atTop (𝓝 (1 / 2)) := by
    simpa only [principalDiagonalPolynomialCoeff] using
      polynomial_diagonal_pure_power_tendsto_half p hp
  have hn := (principal_harmonic_supercritical_tendsto_realZeta 2
    (by norm_num)).comp (principal_polynomial_cutoff_tendsto_atTop p (by linarith))
  have hd := principal_harmonic_critical_asymptotic
  have hm := (ha.mul hn).div (hd.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have he : (1 / 2 : ℝ) * realZeta 2 / (1 : ℝ) ^ 2 = realZeta 2 / 2 := by ring
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
  exact principal_diagonal_second_critical_normalization p C hC

end
end NRRGProportionalCutoff
