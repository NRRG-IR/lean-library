import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.Equilibrium

/-! # Equilibrium Coefficients -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Universal proportions of the two limiting antagonist contributions. -/
theorem principal_logarithmic_equilibrium_proportions (p : ℝ) (hp : 1 < p) :
    (principalLogarithmicDiagonalCoefficient p *
      Real.exp (2 * principalLogarithmicEquilibrium p)) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) = (p - 1) / p ∧
    ((1 / 3) * Real.exp (-2 * (p - 1) * principalLogarithmicEquilibrium p)) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) = 1 / p := by
  let q := principalLogarithmicEquilibrium p
  let A := principalLogarithmicDiagonalCoefficient p * Real.exp (2 * q)
  let B := (1 / 3 : ℝ) * Real.exp (-2 * (p - 1) * q)
  have hB : 0 < B := mul_pos (by norm_num) (Real.exp_pos _)
  have hp0 : 0 < p := by linarith
  have hbal : A = (p - 1) * B := principal_logarithmic_equilibrium_balance p hp
  change A / (A + B) = (p - 1) / p ∧ B / (A + B) = 1 / p
  have hsum : A + B = p * B := by rw [hbal]; ring
  rw [hsum, hbal]
  constructor <;> field_simp [ne_of_gt hp0, ne_of_gt hB]

/-- The canonical polynomial exponent encodes the optimal proportions. -/
theorem principal_logarithmic_equilibrium_canonical_proportions (p : ℝ) (hp : 1 < p) :
    (principalLogarithmicDiagonalCoefficient p *
      Real.exp (2 * principalLogarithmicEquilibrium p)) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) =
        2 * (1 - principalCanonicalEquilibriumExponent p) ∧
    ((1 / 3) * Real.exp (-2 * (p - 1) * principalLogarithmicEquilibrium p)) /
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) =
        2 * principalCanonicalEquilibriumExponent p - 1 := by
  obtain ⟨hd, ho⟩ := principal_logarithmic_equilibrium_proportions p hp
  have hp0 : 0 < p := by linarith
  rw [hd, ho]
  unfold principalCanonicalEquilibriumExponent
  constructor <;> field_simp [ne_of_gt hp0] <;> ring

/-- Closed form of the globally minimal logarithmic leading coefficient. -/
theorem principal_logarithmic_equilibrium_minimum_coefficient (p : ℝ) (hp : 1 < p) :
    principalLogarithmicProfile p (principalLogarithmicEquilibrium p) =
      (p / 3) * (3 * principalLogarithmicDiagonalCoefficient p / (p - 1)) ^ ((p - 1) / p) := by
  let D := principalLogarithmicDiagonalCoefficient p
  let q := principalLogarithmicEquilibrium p
  let B := (1 / 3 : ℝ) * Real.exp (-2 * (p - 1) * q)
  have hD : 0 < D := principal_logarithmic_diagonal_coefficient_pos p hp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hv : 0 < 3 * D / (p - 1) := div_pos (by positivity) hp1
  have hrec : 3 * D / (p - 1) = ((p - 1) / (3 * D))⁻¹ := by
    rw [inv_div]
  have hlog : Real.log (3 * D / (p - 1)) = -Real.log ((p - 1) / (3 * D)) := by
    rw [hrec, Real.log_inv]
  have hexp : -2 * (p - 1) * q = Real.log (3 * D / (p - 1)) * ((p - 1) / p) := by
    rw [hlog]
    change -2 * (p - 1) * (Real.log ((p - 1) / (3 * D)) / (2 * p)) = _
    ring
  have hbal : D * Real.exp (2 * q) = (p - 1) * B :=
    principal_logarithmic_equilibrium_balance p hp
  change D * Real.exp (2 * q) + B = _
  rw [hbal]
  change (p - 1) * B + B = (p / 3) * (3 * D / (p - 1)) ^ ((p - 1) / p)
  rw [Real.rpow_def_of_pos hv]
  dsimp [B]
  rw [hexp]
  ring

end
end NRRGProportionalCutoff
