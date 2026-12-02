import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ZeroExponent
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Sampling.RatioConvergence

/-!
# Exact and asymptotic polynomial-cutoff harmonic growth at exponent zero

The zero-exponent case provides a formally established endpoint for the
power-sum asymptotic H_K(s) ~ K^(1-s)/(1-s). In particular, the ceiling
cutoff has the correct asymptotic harmonic mass, and its concentration
is exactly the reciprocal of the integer cutoff.
-/

namespace NRRGProportionalCutoff

open Filter
noncomputable section

/-- Exact polynomial-cutoff harmonic mass at exponent zero. -/
theorem polynomial_harmonic_zero (C : ℕ) (p : ℝ) :
    harmonic (Nat.ceil ((C : ℝ) ^ p)) 0 =
      (Nat.ceil ((C : ℝ) ^ p) : ℝ) := by
  exact principal_harmonic_zero _

/-- The zero-exponent harmonic mass has the predicted power-law asymptotic. -/
theorem polynomial_harmonic_zero_ratio_tendsto_one
    (p : ℝ) (hp : 0 < p) :
    Tendsto
      (fun C : ℕ =>
        harmonic (Nat.ceil ((C : ℝ) ^ p)) 0 / (C : ℝ) ^ p)
      atTop (nhds 1) := by
  convert polynomial_cutoff_ratio_tendsto_one p hp using 1
  ext C
  rw [principal_harmonic_zero]

/-- At exponent zero, the concentration quotient times the cutoff is one. -/
theorem polynomial_harmonic_zero_concentration_normalization
    (C : ℕ) (p : ℝ)
    (hK : 1 ≤ Nat.ceil ((C : ℝ) ^ p)) :
    (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * (0 : ℝ)) /
          harmonic (Nat.ceil ((C : ℝ) ^ p)) 0 ^ 2) = 1 := by
  rw [principal_harmonic_concentration_zero _ hK]
  have hk : (Nat.ceil ((C : ℝ) ^ p) : ℝ) ≠ 0 := by
    exact_mod_cast (show Nat.ceil ((C : ℝ) ^ p) ≠ 0 by omega)
  field_simp

end
end NRRGProportionalCutoff
