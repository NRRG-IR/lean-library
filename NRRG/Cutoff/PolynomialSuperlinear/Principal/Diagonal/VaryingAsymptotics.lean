import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.VaryingAmplification

/-! # Varying Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Moving-exponent diagonal asymptotics in the intermediate regime.
The normalization retains the actual exponent at each capacity. -/
theorem principal_diagonal_varying_intermediate_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (a : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1)
    (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p + 1 - 2 * s C) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s C) / harmonic C (s C) ^ 2)))
      atTop (𝓝 ((1 - a) ^ 2 * realZeta (2 * a) / 2)) := by
  have hc : Tendsto (fun C : ℕ => principalDiagonalPolynomialCoeff p C /
      (C : ℝ) ^ (1 - p)) atTop (𝓝 (1 / 2)) := by
    simpa only [principalDiagonalPolynomialCoeff] using
      polynomial_diagonal_pure_power_tendsto_half p hp
  have hs2 : Tendsto (fun C : ℕ => 2 * s C) atTop (𝓝 (2 * a)) := by
    simpa only [Pi.mul_def] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hs)
  have hn := principal_harmonic_varying_supercritical_tendsto_realZeta
    (fun C : ℕ => Nat.ceil ((C : ℝ) ^ p)) (fun C : ℕ => 2 * s C)
    (2 * a) (by linarith) (principal_polynomial_cutoff_tendsto_atTop p (by linarith)) hs2
  have hd := principal_harmonic_varying_subcritical_asymptotic
    (fun C : ℕ => C) s a (by linarith) ha1 tendsto_id hs
  have hpos : 0 < 1 - a := by linarith
  have hne : (1 / (1 - a)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (div_pos (by norm_num) hpos))
  have hm := (hc.mul hn).div (hd.pow 2) hne
  have he : (1 / 2 : ℝ) * realZeta (2 * a) / (1 / (1 - a)) ^ 2 =
      (1 - a) ^ 2 * realZeta (2 * a) / 2 := by
    field_simp [ne_of_gt hpos]
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact principal_diagonal_intermediate_normalization p (s C) C hC

end
end NRRGProportionalCutoff
