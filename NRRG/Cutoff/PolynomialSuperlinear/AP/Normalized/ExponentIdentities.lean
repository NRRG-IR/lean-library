import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.EnvelopeLimit

/-!
# Algebraic identities for normalization at the AP comparison scale

These identities separate the exponent bookkeeping from the final
second-moment squeeze argument.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The singleton exponent gap is exactly `1 + 1/p`. -/
theorem ap_singleton_gap_eq (p : ℝ) :
    (p + 1) - (p - 1 / p) = 1 + 1 / p := by
  ring

/-- The higher-support exponent gap has its positive square form. -/
theorem ap_higher_support_gap_eq (p : ℝ) (hp : p ≠ 0) :
    (2 * p - 2) - (p - 1 / p) = (p - 1) ^ 2 / p := by
  field_simp
  ring

/-- Moving a normalization power into a reciprocal power produces
exactly the difference of the exponents. -/
theorem ap_normalize_reciprocal_power (x a b : ℝ) (hx : 0 < x) :
    x ^ a / x ^ b = 1 / x ^ (b - a) := by
  rw [Real.rpow_sub hx]
  have ha : x ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx a)
  have hb : x ^ b ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx b)
  field_simp

/-- Normalizing the singleton power denominator leaves the first
strictly positive exponent gap. -/
theorem ap_singleton_normalized_power (x p : ℝ) (hx : 0 < x) :
    x ^ (p - 1 / p) / x ^ (p + 1) =
      1 / x ^ ((p + 1) - (p - 1 / p)) := by
  exact ap_normalize_reciprocal_power x _ _ hx

/-- Normalizing the higher-support power denominator leaves the
second strictly positive exponent gap. -/
theorem ap_higher_support_normalized_power (x p : ℝ) (hx : 0 < x) :
    x ^ (p - 1 / p) / x ^ (2 * p - 2) =
      1 / x ^ ((2 * p - 2) - (p - 1 / p)) := by
  exact ap_normalize_reciprocal_power x _ _ hx

end
end NRRGProportionalCutoff
