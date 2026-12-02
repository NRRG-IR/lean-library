import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.CriticalLogarithmicDivergence

/-! # Supercritical Divergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Strict positivity of the supercritical diagonal leading coefficient. -/
theorem principal_diagonal_supercritical_coefficient_pos (s : ℝ) (hs : 1 < s) :
    0 < realZeta (2 * s) / (2 * realZeta s ^ 2) := by
  have hz := principal_concentration_realZeta_one_le s hs
  have hz2 := principal_concentration_realZeta_one_le (2 * s) (by linarith)
  have hpos : 0 < realZeta s := by linarith
  exact div_pos (by linarith) (mul_pos (by norm_num) (pow_pos hpos 2))

/-- The canonically normalized diagonal diverges for every fixed s > 1. -/
theorem principal_supercritical_diagonal_divergence
    (p s : ℝ) (hp : 1 < p) (hs : 1 < s) :
    Tendsto (polynomialPrincipalDiagonal p (fun _ => s)) atTop atTop := by
  let f : ℕ → ℝ := fun C => principalDiagonalPolynomialCoeff p C *
    (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2)
  have hf : Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1) * f C)
      atTop (𝓝 (realZeta (2 * s) / (2 * realZeta s ^ 2))) := by
    simpa only [f] using principal_diagonal_supercritical_asymptotic p s hp hs
  have he := principal_second_critical_excess_pos p hp
  have hab : p - 1 < p - 1 / p := by linarith
  have hd := principal_positive_limit_power_divergence f
    (p - 1) (p - 1 / p) (realZeta (2 * s) / (2 * realZeta s ^ 2))
    hab (principal_diagonal_supercritical_coefficient_pos s hs) hf
  apply Filter.Tendsto.congr' _ hd
  filter_upwards with C
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  change (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) / (2 * (K : ℝ)) -
        (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        (harmonic K (2 * s) / harmonic C s ^ 2)) =
    (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) / (2 * (K : ℝ)) -
        (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        harmonic K (2 * s)) / harmonic C s ^ 2
  ring

/-- The original normalized benchmark moment diverges for every fixed s > 1. -/
theorem principal_supercritical_moment_divergence
    (p s : ℝ) (hp : 1 < p) (hs : 1 < s) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => s)) atTop atTop := by
  apply principal_divergence_of_eventually_le
    (polynomialPrincipalDiagonal p (fun _ => s)) _
    (principal_supercritical_diagonal_divergence p s hp hs)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with C hC
  exact (polynomialPrincipal_components_le_moment p hp (fun _ => s) C hC).1

end
end NRRGProportionalCutoff
