import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.ExponentIdentities
import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.Feasibility

/-!
# Algebraic normalization of the finite polynomial-ceiling envelope

The first theorem is an exact rational identity, independent of the
real-power algebra. It makes the final squeeze proof modular.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact normalization of the two terms in the finite envelope, expressed
in terms of three positive power values. -/
theorem ap_normalized_finite_envelope_algebra
    (t u v L A : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    t * (A * L / (2 * u) + 30 * A ^ 2 * L ^ 2 / v) =
      (A / 2) * (L * t / u) +
        (30 * A ^ 2) * (L ^ 2 * t / v) := by
  field_simp

/-- The same identity with the singleton and quadratic denominators
in the exact factored form used by the finite second-moment bound. -/
theorem ap_normalized_ceiling_envelope_algebra
    (t c q L A : ℝ) (hc : c ≠ 0) (hq : q ≠ 0) :
    t * (A * L / (2 * c * q) +
      30 * c ^ 2 * (A ^ 2 * L ^ 2 / q ^ 2)) =
      (A / 2) * (L * t / (c * q)) +
        (30 * A ^ 2) * (L ^ 2 * (t * c ^ 2) / q ^ 2) := by
  field_simp

end
end NRRGProportionalCutoff
