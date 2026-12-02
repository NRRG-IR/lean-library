import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.ComponentAsymptotics

/-! # Limit Profile -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Diagonal leading coefficient at the canonical polynomial equilibrium. -/
def principalLogarithmicDiagonalCoefficient (p : ℝ) : ℝ :=
  (p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p)

/-- Complete second-moment profile at the critical logarithmic scale. -/
def principalLogarithmicProfile (p t : ℝ) : ℝ :=
  principalLogarithmicDiagonalCoefficient p * Real.exp (2 * t) +
    (1 / 3) * Real.exp (-2 * (p - 1) * t)

/-- Arbitrary convergent logarithmic perturbations have the stated profile. -/
theorem principal_logarithmic_profile_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (t : ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop
      (𝓝 (principalLogarithmicProfile p t)) := by
  have hd := principal_diagonal_logarithmic_asymptotic p hp s t hs ht
  have ho := principal_offDiagonal_logarithmic_asymptotic p hp s t hs ht
  have hm := polynomialPrincipal_moment_tendsto_of_components p hp s _ _ hd ho
  unfold principalLogarithmicProfile principalLogarithmicDiagonalCoefficient
  rw [mul_comm ((p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p)),
    mul_comm (1 / 3 : ℝ)]
  exact hm

/-- The zero perturbation recovers the fixed canonical coefficient. -/
theorem principal_logarithmic_profile_zero (p : ℝ) :
    principalLogarithmicProfile p 0 = principalCanonicalLimit p := by
  unfold principalLogarithmicProfile principalLogarithmicDiagonalCoefficient
    principalCanonicalLimit
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- The diagonal coefficient is strictly positive for superlinear cutoffs. -/
theorem principal_logarithmic_diagonal_coefficient_pos (p : ℝ) (hp : 1 < p) :
    0 < principalLogarithmicDiagonalCoefficient p := by
  have hp0 : 0 < p := by linarith
  have hz := principal_concentration_realZeta_one_le (1 + 1 / p)
    (by linarith [one_div_pos.mpr hp0])
  unfold principalLogarithmicDiagonalCoefficient
  exact mul_pos (div_pos (pow_pos (show 0 < p - 1 by linarith) 2)
    (by positivity)) (by linarith)

/-- Every finite logarithmic perturbation has a positive limiting moment. -/
theorem principal_logarithmic_profile_pos (p t : ℝ) (hp : 1 < p) :
    0 < principalLogarithmicProfile p t := by
  unfold principalLogarithmicProfile
  exact add_pos
    (mul_pos (principal_logarithmic_diagonal_coefficient_pos p hp) (Real.exp_pos _))
    (mul_pos (by norm_num) (Real.exp_pos _))

end
end NRRGProportionalCutoff
