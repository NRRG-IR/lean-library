import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.FirstCriticalAsymptotics

/-! # Intermediate Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact intermediate diagonal normalization, valid at every positive capacity. -/
theorem principal_diagonal_intermediate_normalization
    (p s : ℝ) (C : ℕ) (hC : 1 ≤ C) :
    (principalDiagonalPolynomialCoeff p C / (C : ℝ) ^ (1 - p)) *
      harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) /
      (harmonic C s / (C : ℝ) ^ (1 - s)) ^ 2 =
    (C : ℝ) ^ (p + 1 - 2 * s) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2)) := by
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hh := principal_harmonic_pos C s hC
  have he : ((C : ℝ) ^ (1 - s)) ^ 2 =
      (C : ℝ) ^ (p + 1 - 2 * s) * (C : ℝ) ^ (1 - p) := by
    rw [pow_two, ← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1; ring
  rw [div_pow, he]
  generalize principalDiagonalPolynomialCoeff p C = a
  field_simp [ne_of_gt hh, ne_of_gt (Real.rpow_pos_of_pos hc (1 - p)),
    ne_of_gt (Real.rpow_pos_of_pos hc (p + 1 - 2 * s))]

/-- Exact intermediate diagonal asymptotics for one half < s < one. -/
theorem principal_diagonal_intermediate_asymptotic
    (p s : ℝ) (hp : 1 < p) (hs : 1 / 2 < s) (hs1 : s < 1) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p + 1 - 2 * s) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2)))
      atTop (𝓝 ((1 - s) ^ 2 * realZeta (2 * s) / 2)) := by
  have ha : Tendsto (fun C : ℕ => principalDiagonalPolynomialCoeff p C /
      (C : ℝ) ^ (1 - p)) atTop (𝓝 (1 / 2)) := by
    simpa only [principalDiagonalPolynomialCoeff] using
      polynomial_diagonal_pure_power_tendsto_half p hp
  have hn := (principal_harmonic_supercritical_tendsto_realZeta (2 * s)
    (by linarith)).comp (principal_polynomial_cutoff_tendsto_atTop p (by linarith))
  have hd := principal_harmonic_subcritical_asymptotic s (by linarith) hs1
  have hpos : 0 < 1 - s := by linarith
  have hne : (1 / (1 - s)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (div_pos (by norm_num) hpos))
  have hm := (ha.mul hn).div (hd.pow 2) hne
  have he : (1 / 2 : ℝ) * realZeta (2 * s) / (1 / (1 - s)) ^ 2 =
      (1 - s) ^ 2 * realZeta (2 * s) / 2 := by
    field_simp [ne_of_gt hpos]
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact principal_diagonal_intermediate_normalization p s C hC

end
end NRRGProportionalCutoff
