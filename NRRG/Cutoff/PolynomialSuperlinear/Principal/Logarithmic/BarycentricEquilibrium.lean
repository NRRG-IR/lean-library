import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.EquilibriumCoefficients

/-! # Barycentric Equilibrium -/

namespace NRRGProportionalCutoff
noncomputable section

/-- The canonical exponent is the barycenter of the two critical harmonic
exponents, weighted by the optimal logarithmic antagonist contributions. -/
theorem principal_logarithmic_equilibrium_barycenter (p : ℝ) (hp : 1 < p) :
    principalCanonicalEquilibriumExponent p =
      ((1 / 2) * (principalLogarithmicDiagonalCoefficient p *
        Real.exp (2 * principalLogarithmicEquilibrium p)) +
        (1 / 3) * Real.exp (-2 * (p - 1) * principalLogarithmicEquilibrium p)) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) := by
  obtain ⟨hd, ho⟩ := principal_logarithmic_equilibrium_canonical_proportions p hp
  rw [add_div, mul_div_assoc, hd, ho]
  ring

/-- The two barycentric coordinates of a real number relative to 1/2 and 1
are uniquely determined by their sum and weighted mean. -/
theorem principal_harmonic_barycentric_weights_unique (s d o : ℝ)
    (hsum : d + o = 1) (hmean : (1 / 2) * d + o = s) :
    d = 2 * (1 - s) ∧ o = 2 * s - 1 := by
  constructor <;> linarith

/-- The canonical exponent uniquely determines the normalized optimal
antagonist allocation among all pairs of weights summing to one. -/
theorem principal_logarithmic_equilibrium_barycentric_allocation_iff
    (p : ℝ) (hp : 1 < p) (d o : ℝ) :
    (d + o = 1 ∧ (1 / 2) * d + o = principalCanonicalEquilibriumExponent p) ↔
    (d = (principalLogarithmicDiagonalCoefficient p *
      Real.exp (2 * principalLogarithmicEquilibrium p)) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) ∧
    o = ((1 / 3) * Real.exp (-2 * (p - 1) * principalLogarithmicEquilibrium p)) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p)) := by
  obtain ⟨hd, ho⟩ := principal_logarithmic_equilibrium_canonical_proportions p hp
  rw [hd, ho]
  constructor
  · rintro ⟨hsum, hmean⟩
    exact principal_harmonic_barycentric_weights_unique _ _ _ hsum hmean
  · rintro ⟨hd', ho'⟩
    constructor <;> linarith

/-- The barycentric weights are strictly interior for every superlinear cutoff. -/
theorem principal_logarithmic_equilibrium_barycentric_interior (p : ℝ) (hp : 1 < p) :
    0 < 2 * (1 - principalCanonicalEquilibriumExponent p) ∧
    0 < 2 * principalCanonicalEquilibriumExponent p - 1 := by
  obtain ⟨hl, hu⟩ := principal_canonical_equilibrium_range p hp
  constructor <;> linarith

end
end NRRGProportionalCutoff
