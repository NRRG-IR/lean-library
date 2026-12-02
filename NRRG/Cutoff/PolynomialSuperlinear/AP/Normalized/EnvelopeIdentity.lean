import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.FiniteBound

/-!
# Exact normalization of the polynomial-cutoff second-moment envelope

This is an algebraic identity, independent of any asymptotic argument.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The factored finite envelope, after normalization, is exactly the
vanishing actual-gap envelope. -/
theorem ap_normalized_finite_envelope_eq_actual_gaps
    (x p : ℝ) (hx : 0 < x) (hp : p ≠ 0) :
    x ^ (p - 1 / p) *
        (((1 + Real.log 2 + p) * (1 + Real.log x)) /
            (2 * x * x ^ p) +
          30 * x ^ 2 *
            (((1 + Real.log 2 + p) ^ 2 * (1 + Real.log x) ^ 2) /
              (x ^ p) ^ 2)) =
      ((1 + Real.log 2 + p) / 2) *
          ((1 + Real.log x) / x ^ (1 + 1 / p)) +
        (30 * (1 + Real.log 2 + p) ^ 2) *
          ((1 + Real.log x) ^ 2 / x ^ ((p - 1) ^ 2 / p)) := by
  have h1 : x ^ (p - 1 / p) / (x * x ^ p) =
      1 / x ^ (1 + 1 / p) := by
    rw [ap_singleton_power_denominator x p hx]
    rw [ap_normalize_reciprocal_power x (p - 1 / p) (p + 1) hx]
    rw [ap_singleton_gap_eq]
  have h2 : x ^ (p - 1 / p) * x ^ 2 / (x ^ p) ^ 2 =
      1 / x ^ ((p - 1) ^ 2 / p) := by
    rw [ap_quadratic_power_denominator x p hx]
    have htwo : x ^ (2 : ℕ) = x ^ (2 : ℝ) :=
      (Real.rpow_natCast x 2).symm
    rw [htwo, ← Real.rpow_add hx]
    rw [ap_normalize_reciprocal_power x (p - 1 / p + 2) (2 * p) hx]
    have he : 2 * p - (p - 1 / p + 2) = (p - 1) ^ 2 / p := by
      field_simp
      ring
    rw [he]
  calc
    _ = ((1 + Real.log 2 + p) / 2) * (1 + Real.log x) *
          (x ^ (p - 1 / p) / (x * x ^ p)) +
        (30 * (1 + Real.log 2 + p) ^ 2) * (1 + Real.log x) ^ 2 *
          (x ^ (p - 1 / p) * x ^ 2 / (x ^ p) ^ 2) := by ring
    _ = _ := by rw [h1, h2]; ring

end
end NRRGProportionalCutoff
