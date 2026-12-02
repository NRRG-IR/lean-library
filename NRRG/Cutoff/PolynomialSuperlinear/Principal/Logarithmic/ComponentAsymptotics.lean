import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.PerturbationTransfer

/-! # Component Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Canonically normalized diagonal limit under a finite logarithmic perturbation. -/
theorem principal_diagonal_logarithmic_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (t : ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto (polynomialPrincipalDiagonal p s) atTop
      (𝓝 (Real.exp (2 * t) * ((p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p)))) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).2
  have hd := principal_diagonal_varying_intermediate_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) hr.1 hr.2 hs
  rw [principal_canonical_equilibrium_coefficient p hp] at hd
  have hm := (principal_diagonal_logarithmic_perturbation_factor p s t ht).mul hd
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  change (C : ℝ) ^ (2 * (s C - principalCanonicalEquilibriumExponent p)) *
      ((C : ℝ) ^ (p + 1 - 2 * s C) *
        (((C : ℝ) / (2 * (K : ℝ)) -
          (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K (2 * s C) / harmonic C (s C) ^ 2))) =
    (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) / (2 * (K : ℝ)) -
        (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        harmonic K (2 * s C)) / harmonic C (s C) ^ 2
  rw [← mul_assoc, ← Real.rpow_add hc]
  have hex : 2 * (s C - principalCanonicalEquilibriumExponent p) +
      (p + 1 - 2 * s C) = p - 1 / p := by linarith
  rw [hex]
  ring

/-- Canonically normalized off-diagonal limit under a finite logarithmic perturbation. -/
theorem principal_offDiagonal_logarithmic_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (t : ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto (polynomialPrincipalOffDiagonal p s) atTop
      (𝓝 (Real.exp (-2 * (p - 1) * t) * (1 / 3))) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).1
  have ho := principal_offDiagonal_varying_subcritical_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) (by linarith [hr.1]) hr.2 hs
  have hm := (principal_offDiagonal_logarithmic_perturbation_factor p s t ht).mul ho
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  change (C : ℝ) ^ (-2 * (p - 1) * (s C - principalCanonicalEquilibriumExponent p)) *
      ((C : ℝ) ^ (2 * s C * (p - 1)) *
        ((harmonic K (s C) / harmonic C (s C)) ^ 2 *
          ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))))) =
    (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        harmonic K (s C) ^ 2) / harmonic C (s C) ^ 2
  rw [← mul_assoc, ← Real.rpow_add hc]
  have hex : -2 * (p - 1) * (s C - principalCanonicalEquilibriumExponent p) +
      2 * s C * (p - 1) = p - 1 / p := by
    calc
      _ = 2 * principalCanonicalEquilibriumExponent p * (p - 1) := by ring
      _ = _ := he
  rw [hex]
  ring

end
end NRRGProportionalCutoff
