import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.DirectionalDivergence

/-! # Absolute Coercivity -/

open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Eventual lower bound for the diagonal antagonist. -/
theorem principal_logarithmic_diagonal_eventual_lower
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    ∀ᶠ C : ℕ in atTop,
      principalLogarithmicDiagonalCoefficient p / 2 * Real.exp (2 * ((s C -
          principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))) ≤
        polynomialPrincipalDiagonal p s C := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).2
  have hd := principal_diagonal_varying_intermediate_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) hr.1 hr.2 hs
  rw [principal_canonical_equilibrium_coefficient p hp] at hd
  have hb := hd.eventually (Ioi_mem_nhds (show principalLogarithmicDiagonalCoefficient p / 2 <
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
  rw [mul_comm (principalLogarithmicDiagonalCoefficient p / 2)]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

/-- Eventual lower bound for the offDiagonal antagonist. -/
theorem principal_logarithmic_offDiagonal_eventual_lower
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    ∀ᶠ C : ℕ in atTop,
      (1 / 6 : ℝ) * Real.exp ((-2 * (p - 1)) * ((s C - principalCanonicalEquilibriumExponent p) *
          Real.log (C : ℝ))) ≤
        polynomialPrincipalOffDiagonal p s C := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := (principal_canonical_equilibrium_decay p hp).1
  have ho := principal_offDiagonal_varying_subcritical_asymptotic p hp s
    (principalCanonicalEquilibriumExponent p) (by linarith [hr.1]) hr.2 hs
  have hb := ho.eventually (Ioi_mem_nhds (show (1 / 6 : ℝ) < (1 / 3 : ℝ) from by norm_num))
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
  rw [mul_comm (1 / 6 : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_of_lt hb) (Real.rpow_nonneg (le_of_lt hc) _)

def principalLogarithmicCoercivityConstant (p : ℝ) : ℝ :=
  min (principalLogarithmicDiagonalCoefficient p / 2) (1 / 6)

def principalLogarithmicCoercivityRate (p : ℝ) : ℝ :=
  2 * min 1 (p - 1)

theorem principal_logarithmic_coercivity_constants_pos (p : ℝ) (hp : 1 < p) :
    0 < principalLogarithmicCoercivityConstant p ∧
    0 < principalLogarithmicCoercivityRate p := by
  constructor
  · unfold principalLogarithmicCoercivityConstant
    exact lt_min (by linarith [principal_logarithmic_diagonal_coefficient_pos p hp]) (by norm_num)
  · unfold principalLogarithmicCoercivityRate
    exact mul_pos (by norm_num) (lt_min (by norm_num) (by linarith))

theorem principal_logarithmic_absolute_coercivity
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    ∀ᶠ C : ℕ in atTop,
      principalLogarithmicCoercivityConstant p *
        Real.exp (principalLogarithmicCoercivityRate p *
          |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)|) ≤
      polynomialBenchmarkNRRGSecondMoment p s C := by
  have hc := (principal_logarithmic_coercivity_constants_pos p hp).1
  filter_upwards [principal_logarithmic_diagonal_eventual_lower p hp s hs,
    principal_logarithmic_offDiagonal_eventual_lower p hp s hs,
    eventually_ge_atTop (4 : ℕ)] with C hd ho hC
  let t := (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)
  have hm := polynomialPrincipal_components_le_moment p hp s C hC
  have hk1 : principalLogarithmicCoercivityRate p ≤ 2 := by
    unfold principalLogarithmicCoercivityRate
    linarith [min_le_left (1 : ℝ) (p - 1)]
  have hk2 : principalLogarithmicCoercivityRate p ≤ 2 * (p - 1) := by
    unfold principalLogarithmicCoercivityRate
    linarith [min_le_right (1 : ℝ) (p - 1)]
  change principalLogarithmicCoercivityConstant p * Real.exp (principalLogarithmicCoercivityRate p *
      |t|) ≤ _
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk1 ht)
    have hcd : principalLogarithmicCoercivityConstant p ≤
        principalLogarithmicDiagonalCoefficient p / 2 := min_le_left _ _
    exact le_trans (mul_le_mul hcd hx (Real.exp_nonneg _) (le_trans hc.le hcd)) (le_trans hd hm.1)
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [abs_of_nonpos ht']
    have hx : Real.exp (principalLogarithmicCoercivityRate p * -t) ≤ Real.exp ((-2 * (p - 1)) *
        t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hk2 (neg_nonneg.mpr ht')]
    have hco : principalLogarithmicCoercivityConstant p ≤ (1 / 6 : ℝ) := min_le_right _ _
    exact le_trans (mul_le_mul hco hx (Real.exp_nonneg _) (le_trans hc.le hco)) (le_trans ho hm.2)

theorem principal_logarithmic_absolute_moment_divergence
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)|) atTop atTop) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop atTop := by
  obtain ⟨hc, hk⟩ := principal_logarithmic_coercivity_constants_pos p hp
  have hx : Tendsto (fun C : ℕ => principalLogarithmicCoercivityRate p *
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)|) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 ht) (b / principalLogarithmicCoercivityRate p)] with C hC
    simpa only [mul_comm] using (div_le_iff₀ hk).mp hC
  have he := Real.tendsto_exp_atTop.comp hx
  apply tendsto_atTop.2
  intro b
  filter_upwards [principal_logarithmic_absolute_coercivity p hp s hs,
    (tendsto_atTop.1 he) (b / principalLogarithmicCoercivityConstant p)] with C hC hE
  have hB := (div_le_iff₀ hc).mp hE
  exact le_trans (by simpa only [Function.comp_apply, mul_comm] using hB) hC

end
end NRRGProportionalCutoff
