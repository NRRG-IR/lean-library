import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.SubcanonicalDivergence
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.SupercriticalAsymptotics

/-! # Supercanonical Intermediate Divergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Strict excess normalization above the canonical balance. -/
theorem principal_supercanonical_intermediate_excess_normalization
    (p s : ℝ) (hp : 1 < p)
    (hs : principalCanonicalEquilibriumExponent p < s) :
    p + 1 - 2 * s < p - 1 / p := by
  have he := (principal_canonical_equilibrium_decay p hp).2
  linarith

/-- The intermediate diagonal leading coefficient is strictly positive. -/
theorem principal_diagonal_intermediate_coefficient_pos
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s < 1) :
    0 < (1 - s) ^ 2 * realZeta (2 * s) / 2 := by
  have hz := principal_concentration_realZeta_one_le (2 * s) (by linarith)
  have ha : 0 < 1 - s := by linarith
  exact div_pos (mul_pos (pow_pos ha 2) (by linarith)) (by norm_num)

/-- The original normalized diagonal component diverges above equilibrium below one. -/
theorem principal_supercanonical_intermediate_diagonal_divergence
    (p s : ℝ) (hp : 1 < p)
    (hs : principalCanonicalEquilibriumExponent p < s) (hs1 : s < 1) :
    Tendsto (polynomialPrincipalDiagonal p (fun _ => s)) atTop atTop := by
  have hs2 : 1 / 2 < s := (principal_canonical_equilibrium_range p hp).1.trans hs
  let f : ℕ → ℝ := fun C => principalDiagonalPolynomialCoeff p C *
    (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2)
  have hf : Tendsto (fun C : ℕ => (C : ℝ) ^ (p + 1 - 2 * s) * f C)
      atTop (𝓝 ((1 - s) ^ 2 * realZeta (2 * s) / 2)) := by
    simpa only [f] using principal_diagonal_intermediate_asymptotic p s hp hs2 hs1
  have hd := principal_positive_limit_power_divergence f
    (p + 1 - 2 * s) (p - 1 / p) ((1 - s) ^ 2 * realZeta (2 * s) / 2)
    (principal_supercanonical_intermediate_excess_normalization p s hp hs)
    (principal_diagonal_intermediate_coefficient_pos s hs2 hs1) hf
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

/-- Every fixed supercanonical intermediate exponent has divergent normalized moment. -/
theorem principal_supercanonical_intermediate_moment_divergence
    (p s : ℝ) (hp : 1 < p)
    (hs : principalCanonicalEquilibriumExponent p < s) (hs1 : s < 1) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => s)) atTop atTop := by
  apply principal_divergence_of_eventually_le
    (polynomialPrincipalDiagonal p (fun _ => s)) _
    (principal_supercanonical_intermediate_diagonal_divergence p s hp hs hs1)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with C hC
  exact (polynomialPrincipal_components_le_moment p hp (fun _ => s) C hC).1

end
end NRRGProportionalCutoff
