import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.SecondCriticalAsymptotics

/-! # Supercritical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact supercritical diagonal normalization at positive capacity. -/
theorem principal_diagonal_supercritical_normalization
    (p s : ℝ) (C : ℕ) (hC : 1 ≤ C) :
    (principalDiagonalPolynomialCoeff p C / (C : ℝ) ^ (1 - p)) *
      harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2 =
    (C : ℝ) ^ (p - 1) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2)) := by
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hh := principal_harmonic_pos C s hC
  have he : (1 - p : ℝ) = -(p - 1) := by ring
  rw [he, Real.rpow_neg hc.le]
  generalize principalDiagonalPolynomialCoeff p C = a
  field_simp [ne_of_gt hh, ne_of_gt (Real.rpow_pos_of_pos hc (p - 1))]

/-- Exact diagonal asymptotics throughout the supercritical regime. -/
theorem principal_diagonal_supercritical_asymptotic
    (p s : ℝ) (hp : 1 < p) (hs : 1 < s) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2)))
      atTop (𝓝 (realZeta (2 * s) / (2 * realZeta s ^ 2))) := by
  have ha : Tendsto (fun C : ℕ => principalDiagonalPolynomialCoeff p C /
      (C : ℝ) ^ (1 - p)) atTop (𝓝 (1 / 2)) := by
    simpa only [principalDiagonalPolynomialCoeff] using
      polynomial_diagonal_pure_power_tendsto_half p hp
  have hn := (principal_harmonic_supercritical_tendsto_realZeta (2 * s)
    (by linarith)).comp (principal_polynomial_cutoff_tendsto_atTop p (by linarith))
  have hd := principal_harmonic_supercritical_tendsto_realZeta s hs
  have hz : 0 < realZeta s := by
    linarith [principal_concentration_realZeta_one_le s hs]
  have hne : realZeta s ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hz)
  have hm := (ha.mul hn).div (hd.pow 2) hne
  have he : (1 / 2 : ℝ) * realZeta (2 * s) / realZeta s ^ 2 =
      realZeta (2 * s) / (2 * realZeta s ^ 2) := by
    field_simp [ne_of_gt hz]
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact principal_diagonal_supercritical_normalization p s C hC

end
end NRRGProportionalCutoff
