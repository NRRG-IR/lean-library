import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.IntrinsicProfile

/-! # Directional Divergence -/

open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- A positive exponential multiplier diverges when its logarithmic argument diverges. -/
theorem principal_logarithmic_power_divergence
    (u : ℕ → ℝ) (q : ℝ)
    (h : Tendsto (fun C : ℕ => q * (u C * Real.log (C : ℝ))) atTop atTop) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (q * u C)) atTop atTop := by
  have he := Real.tendsto_exp_atTop.comp h
  apply Filter.Tendsto.congr' _ he
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  change Real.exp (q * (u C * Real.log (C : ℝ))) = (C : ℝ) ^ (q * u C)
  rw [Real.rpow_def_of_pos hc]
  apply congrArg Real.exp
  ring

/-- Positive logarithmic escape forces divergence of the diagonal component. -/
theorem principal_logarithmic_positive_component_divergence
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)) atTop atTop) :
    Tendsto (polynomialPrincipalDiagonal p s) atTop atTop := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).2
  have hd := principal_diagonal_varying_intermediate_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) hr.1 hr.2 hs
  rw [principal_canonical_equilibrium_coefficient p hp] at hd
  have hx : Tendsto (fun C : ℕ => 2 *
      ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 ht) (b / 2)] with C hx
    linarith
  have hg := principal_logarithmic_power_divergence
    (fun C => s C - principalCanonicalEquilibriumExponent p) 2 hx
  have hm := principal_positive_limit_mul_divergent _ _ (principalLogarithmicDiagonalCoefficient p)
      (principal_logarithmic_diagonal_coefficient_pos p hp) hd hg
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

/-- Positive logarithmic escape forces divergence of the whole moment. -/
theorem principal_logarithmic_positive_moment_divergence
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)) atTop atTop) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop atTop := by
  apply principal_divergence_of_eventually_le _ _
    (principal_logarithmic_positive_component_divergence p hp s hs ht)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with C hC
  exact (polynomialPrincipal_components_le_moment p hp s C hC).1

/-- Negative logarithmic escape forces divergence of the offDiagonal component. -/
theorem principal_logarithmic_negative_component_divergence
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)) atTop atBot) :
    Tendsto (polynomialPrincipalOffDiagonal p s) atTop atTop := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).1
  have ho := principal_offDiagonal_varying_subcritical_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) (by linarith [hr.1]) hr.2 hs
  have hx : Tendsto (fun C : ℕ => (-2 * (p - 1)) *
      ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atBot.1 ht) (b / (-2 * (p - 1)))] with C hx
    have hn : -2 * (p - 1) < 0 := by linarith
    have hh := (le_div_iff_of_neg hn).mp hx
    nlinarith [hh]
  have hg := principal_logarithmic_power_divergence
    (fun C => s C - principalCanonicalEquilibriumExponent p) (-2 * (p - 1)) hx
  have hm := principal_positive_limit_mul_divergent _ _ (1 / 3 : ℝ) (by norm_num) ho hg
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

/-- Negative logarithmic escape forces divergence of the whole moment. -/
theorem principal_logarithmic_negative_moment_divergence
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)) atTop atBot) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop atTop := by
  apply principal_divergence_of_eventually_le _ _
    (principal_logarithmic_negative_component_divergence p hp s hs ht)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with C hC
  exact (polynomialPrincipal_components_le_moment p hp s C hC).2

end
end NRRGProportionalCutoff
