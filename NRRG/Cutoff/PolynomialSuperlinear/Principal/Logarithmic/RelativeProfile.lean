import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.Localization

/-! # Relative Profile -/

open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem principal_logarithmic_diagonal_eventual_lower_relative
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (e : ℝ) (heps : 0 < e) :
    ∀ᶠ C : ℕ in atTop,
      ((1 - e) * principalLogarithmicDiagonalCoefficient p) * Real.exp (2 * ((s C -
          principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) ≤
        polynomialPrincipalDiagonal p s C := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).2
  have hd := principal_diagonal_varying_intermediate_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) hr.1 hr.2 hs
  rw [principal_canonical_equilibrium_coefficient p hp] at hd
  have hb := hd.eventually (Ioi_mem_nhds
      (show ((1 - e) * principalLogarithmicDiagonalCoefficient p) <
      principalLogarithmicDiagonalCoefficient p from by
        nlinarith [mul_pos heps (principal_logarithmic_diagonal_coefficient_pos p hp)]))
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with C hb hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  have heq : (C : ℝ) ^ (2 * (s C - principalCanonicalEquilibriumExponent p)) *
      ((C : ℝ) ^ (p + 1 - 2 * s C) *
        (((C : ℝ) / (2 * (K : ℝ)) -
          (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K (2 * s C) / harmonic C (s C) ^ 2))) = polynomialPrincipalDiagonal p s C := by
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
  have hx : (C : ℝ) ^ (2 * (s C - principalCanonicalEquilibriumExponent p)) =
      Real.exp (2 * ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) := by
    rw [Real.rpow_def_of_pos hc]
    apply congrArg Real.exp
    ring
  rw [← hx, ← heq]
  rw [mul_comm (((1 - e) * principalLogarithmicDiagonalCoefficient p))]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

theorem principal_logarithmic_offDiagonal_eventual_lower_relative
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (e : ℝ) (heps : 0 < e) :
    ∀ᶠ C : ℕ in atTop,
      ((1 - e) / 3 : ℝ) * Real.exp ((-2 * (p - 1)) * ((s C -
          principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) ≤
        polynomialPrincipalOffDiagonal p s C := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).1
  have ho := principal_offDiagonal_varying_subcritical_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) (by linarith [hr.1]) hr.2 hs
  have hb := ho.eventually (Ioi_mem_nhds (show ((1 - e) / 3 : ℝ) < (1 / 3 : ℝ) from by linarith))
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with C hb hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  have heq : (C : ℝ) ^ (-2 * (p - 1) * (s C - principalCanonicalEquilibriumExponent p)) *
      ((C : ℝ) ^ (2 * s C * (p - 1)) *
        ((harmonic K (s C) / harmonic C (s C)) ^ 2 *
          ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))))) =
              polynomialPrincipalOffDiagonal p s C := by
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
  have hx : (C : ℝ) ^ ((-2 * (p - 1)) * (s C - principalCanonicalEquilibriumExponent p)) =
      Real.exp ((-2 * (p - 1)) * ((s C - principalCanonicalEquilibriumExponent p) * Real.log
          (C : ℝ))) := by
    rw [Real.rpow_def_of_pos hc]
    apply congrArg Real.exp
    ring
  rw [← hx, ← heq]
  rw [mul_comm ((1 - e) / 3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

theorem principal_logarithmic_diagonal_eventual_upper_relative
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (e : ℝ) (heps : 0 < e) :
    ∀ᶠ C : ℕ in atTop,
      polynomialPrincipalDiagonal p s C ≤
        (((1 + e) * principalLogarithmicDiagonalCoefficient p)) * Real.exp (2 * ((s C -
            principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).2
  have hd := principal_diagonal_varying_intermediate_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) hr.1 hr.2 hs
  rw [principal_canonical_equilibrium_coefficient p hp] at hd
  have hb := hd.eventually (Iio_mem_nhds (show principalLogarithmicDiagonalCoefficient p < ((1 +
      e) * principalLogarithmicDiagonalCoefficient p) from by
        nlinarith [mul_pos heps (principal_logarithmic_diagonal_coefficient_pos p hp)]))
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with C hb hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  have heq : (C : ℝ) ^ (2 * (s C - principalCanonicalEquilibriumExponent p)) *
      ((C : ℝ) ^ (p + 1 - 2 * s C) *
        (((C : ℝ) / (2 * (K : ℝ)) -
          (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K (2 * s C) / harmonic C (s C) ^ 2))) = polynomialPrincipalDiagonal p s C := by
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
  have hx : (C : ℝ) ^ (2 * (s C - principalCanonicalEquilibriumExponent p)) =
      Real.exp (2 * ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) := by
    rw [Real.rpow_def_of_pos hc]
    apply congrArg Real.exp
    ring
  rw [← hx, ← heq]
  rw [mul_comm (((1 + e) * principalLogarithmicDiagonalCoefficient p))]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

theorem principal_logarithmic_offDiagonal_eventual_upper_relative
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (e : ℝ) (heps : 0 < e) :
    ∀ᶠ C : ℕ in atTop,
      polynomialPrincipalOffDiagonal p s C ≤
        ((1 + e) / 3 : ℝ) * Real.exp ((-2 * (p - 1)) * ((s C -
            principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).1
  have ho := principal_offDiagonal_varying_subcritical_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) (by linarith [hr.1]) hr.2 hs
  have hb := ho.eventually (Iio_mem_nhds (show (1 / 3 : ℝ) < ((1 + e) / 3 : ℝ) from by linarith))
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with C hb hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  have heq : (C : ℝ) ^ (-2 * (p - 1) * (s C - principalCanonicalEquilibriumExponent p)) *
      ((C : ℝ) ^ (2 * s C * (p - 1)) *
        ((harmonic K (s C) / harmonic C (s C)) ^ 2 *
          ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))))) =
              polynomialPrincipalOffDiagonal p s C := by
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
  have hx : (C : ℝ) ^ ((-2 * (p - 1)) * (s C - principalCanonicalEquilibriumExponent p)) =
      Real.exp ((-2 * (p - 1)) * ((s C - principalCanonicalEquilibriumExponent p) * Real.log
          (C : ℝ))) := by
    rw [Real.rpow_def_of_pos hc]
    apply congrArg Real.exp
    ring
  rw [← hx, ← heq]
  rw [mul_comm ((1 + e) / 3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

/-- Relative approximation without any boundedness assumption on the displacement. -/
theorem principal_logarithmic_relative_profile_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    Tendsto (fun C : ℕ => polynomialBenchmarkNRRGSecondMoment p s C /
      principalLogarithmicProfile p ((s C - principalCanonicalEquilibriumExponent p) *
        Real.log (C : ℝ))) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro e he
  have he2 : 0 < e / 2 := by linarith
  filter_upwards [principal_logarithmic_diagonal_eventual_lower_relative p hp s hs (e / 2) he2,
    principal_logarithmic_offDiagonal_eventual_lower_relative p hp s hs (e / 2) he2,
    principal_logarithmic_diagonal_eventual_upper_relative p hp s hs (e / 2) he2,
    principal_logarithmic_offDiagonal_eventual_upper_relative p hp s hs (e / 2) he2,
    eventually_ge_atTop (4 : ℕ)] with C hd ho hdu hou hC
  let t := (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)
  have hpos := principal_logarithmic_profile_pos p t hp
  have hl : (1 - e / 2) * principalLogarithmicProfile p t ≤
      polynomialBenchmarkNRRGSecondMoment p s C := by
    rw [polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal p hp s C hC]
    unfold principalLogarithmicProfile
    change ((1 - e / 2) * principalLogarithmicDiagonalCoefficient p) * Real.exp (2 * t) ≤ _ at hd
    change ((1 - e / 2) / 3 : ℝ) * Real.exp (-2 * (p - 1) * t) ≤ _ at ho
    convert add_le_add hd ho using 1; ring
  have hu : polynomialBenchmarkNRRGSecondMoment p s C ≤
      (1 + e / 2) * principalLogarithmicProfile p t := by
    rw [polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal p hp s C hC]
    unfold principalLogarithmicProfile
    change _ ≤ ((1 + e / 2) * principalLogarithmicDiagonalCoefficient p) * Real.exp (2 * t) at hdu
    change _ ≤ ((1 + e / 2) / 3 : ℝ) * Real.exp (-2 * (p - 1) * t) at hou
    convert add_le_add hdu hou using 1; ring
  have hl' := (le_div_iff₀ hpos).2 hl
  have hu' := (div_le_iff₀ hpos).2 hu
  change dist (polynomialBenchmarkNRRGSecondMoment p s C / principalLogarithmicProfile p t) 1 < e
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end
end NRRGProportionalCutoff
