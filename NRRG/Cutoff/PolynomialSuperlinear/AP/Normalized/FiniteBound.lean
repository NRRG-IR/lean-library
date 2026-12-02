import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.PowerDenominators
import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.Feasibility

/-!
# Normalizing the finite AP second-moment estimate

The finite polynomial-ceiling envelope is multiplied by its positive
comparison scale. The subsequent module rewrites the resulting powers
using the previously established exponent-gap identities.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The finite AP second-moment estimate remains valid after multiplication
by the positive comparison power `C ^ (p - 1/p)`. -/
theorem benchmarkAPSecondMoment_normalized_le_factored_envelope
    (C : ℕ) (p : ℝ) (hC : 4 ≤ C) (hp : 1 < p) :
    (C : ℝ) ^ (p - 1 / p) *
        benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) ≤
      (C : ℝ) ^ (p - 1 / p) *
        (((1 + Real.log 2 + p) * (1 + Real.log (C : ℝ))) /
            (2 * (C : ℝ) * (C : ℝ) ^ p) +
          30 * (C : ℝ) ^ 2 *
            (((1 + Real.log 2 + p) ^ 2 *
                (1 + Real.log (C : ℝ)) ^ 2) /
              ((C : ℝ) ^ p) ^ 2)) := by
  have hCpos : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast (show 0 < C by omega)
  exact mul_le_mul_of_nonneg_left
    (benchmarkAPSecondMoment_le_polynomial_ceil_envelope_superlinear
      C p hC hp)
    (le_of_lt (Real.rpow_pos_of_pos hCpos _))

end
end NRRGProportionalCutoff
