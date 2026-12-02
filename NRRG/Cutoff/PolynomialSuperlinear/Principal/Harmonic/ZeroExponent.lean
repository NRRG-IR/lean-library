import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.CoefficientSandwich

/-!
# Exact harmonic growth and concentration at exponent zero

This module establishes an exact reference point for the harmonic asymptotic
analysis. It does not claim the general power-sum asymptotic for s < 1.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- At exponent zero, every rank has unit weight. -/
theorem principal_harmonic_zero (K : ℕ) :
    harmonic K 0 = (K : ℝ) := by
  simp [harmonic]

/-- At exponent zero, harmonic concentration is exactly inverse cutoff size. -/
theorem principal_harmonic_concentration_zero (K : ℕ) (hK : 1 ≤ K) :
    harmonic K (2 * (0 : ℝ)) / (harmonic K 0) ^ 2 =
      1 / (K : ℝ) := by
  have hKne : (K : ℝ) ≠ 0 := by
    exact_mod_cast (show K ≠ 0 by omega)
  simp only [mul_zero, principal_harmonic_zero]
  field_simp

/-- The zero-exponent harmonic mass ratio is exactly the cutoff ratio. -/
theorem principal_harmonic_mass_ratio_zero (C K : ℕ) :
    harmonic K 0 / harmonic C 0 = (K : ℝ) / (C : ℝ) := by
  simp only [principal_harmonic_zero]

end
end NRRGProportionalCutoff
