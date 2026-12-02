import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.AbsoluteCoercivity

/-! # Localization -/

open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Eventual upper bound for the diagonal antagonist. -/
theorem principal_logarithmic_diagonal_eventual_upper
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    ∀ᶠ C : ℕ in atTop,
      polynomialPrincipalDiagonal p s C ≤
        (2 * principalLogarithmicDiagonalCoefficient p) * Real.exp (2 * ((s C -
            principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).2
  have hd := principal_diagonal_varying_intermediate_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) hr.1 hr.2 hs
  rw [principal_canonical_equilibrium_coefficient p hp] at hd
  have hb := hd.eventually (Iio_mem_nhds (show principalLogarithmicDiagonalCoefficient p < 2 *
      principalLogarithmicDiagonalCoefficient p from by
      linarith [principal_logarithmic_diagonal_coefficient_pos p hp]))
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
  rw [mul_comm (2 * principalLogarithmicDiagonalCoefficient p)]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

/-- Eventual upper bound for the offDiagonal antagonist. -/
theorem principal_logarithmic_offDiagonal_eventual_upper
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    ∀ᶠ C : ℕ in atTop,
      polynomialPrincipalOffDiagonal p s C ≤
        (2 / 3 : ℝ) * Real.exp ((-2 * (p - 1)) * ((s C - principalCanonicalEquilibriumExponent p) *
            Real.log (C : ℝ))) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).1
  have ho := principal_offDiagonal_varying_subcritical_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) (by linarith [hr.1]) hr.2 hs
  have hb := ho.eventually (Iio_mem_nhds (show (1 / 3 : ℝ) < (2 / 3 : ℝ) from by norm_num))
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
  rw [mul_comm (2 / 3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

/-- Quantitative localization from an eventual upper bound. -/
theorem principal_logarithmic_localization
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (M : ℝ) (hM : ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ M) :
    ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤
        Real.log (M / principalLogarithmicCoercivityConstant p) /
          principalLogarithmicCoercivityRate p := by
  obtain ⟨hc, hk⟩ := principal_logarithmic_coercivity_constants_pos p hp
  filter_upwards [principal_logarithmic_absolute_coercivity p hp s hs, hM] with C hC hB
  let x := principalLogarithmicCoercivityRate p *
    |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)|
  have hE : Real.exp x ≤ M / principalLogarithmicCoercivityConstant p := by
    apply (le_div_iff₀ hc).2
    rw [mul_comm]
    exact le_trans hC hB
  have hlog := Real.log_le_log (Real.exp_pos x) hE
  rw [Real.log_exp] at hlog
  apply (le_div_iff₀ hk).2
  simpa only [x, mul_comm] using hlog

/-- Bounded logarithmic displacement implies an explicit eventual upper bound. -/
theorem principal_logarithmic_bounded_moment_upper
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (T : ℝ) (hT : ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤ T) :
    ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤
        (2 * principalLogarithmicDiagonalCoefficient p) * Real.exp (2 * T) +
          (2 / 3 : ℝ) * Real.exp (2 * (p - 1) * T) := by
  filter_upwards [principal_logarithmic_diagonal_eventual_upper p hp s hs,
    principal_logarithmic_offDiagonal_eventual_upper p hp s hs, hT,
    eventually_ge_atTop (4 : ℕ)] with C hd ho ht hC
  let t := (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)
  have ht' : |t| ≤ T := ht
  obtain ⟨hl, hu⟩ := abs_le.mp ht'
  have hD : Real.exp (2 * t) ≤ Real.exp (2 * T) :=
    Real.exp_le_exp.mpr (by linarith)
  have hO : Real.exp ((-2 * (p - 1)) * t) ≤ Real.exp (2 * (p - 1) * T) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ p - 1 by linarith) (show 0 ≤ t + T by linarith)]
  rw [polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal p hp s C hC]
  exact add_le_add (le_trans hd (mul_le_mul_of_nonneg_left hD (by
    linarith [principal_logarithmic_diagonal_coefficient_pos p hp])))
    (le_trans ho (mul_le_mul_of_nonneg_left hO (by norm_num)))

/-- Exact eventual boundedness characterization in the canonical convergence regime. -/
theorem principal_logarithmic_boundedness_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    (∃ M : ℝ, ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ M) ↔
    (∃ T : ℝ, ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤ T) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨_, principal_logarithmic_localization p hp s hs M hM⟩
  · rintro ⟨T, hT⟩
    exact ⟨_, principal_logarithmic_bounded_moment_upper p hp s hs T hT⟩

end
end NRRGProportionalCutoff
