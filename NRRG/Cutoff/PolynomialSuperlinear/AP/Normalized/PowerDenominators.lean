import NRRG.Cutoff.PolynomialSuperlinear.AP.Normalized.FiniteEnvelope

/-!
# Polynomial denominators as single real powers

This module removes the factored denominator notation from the finite
second-moment envelope, preparing its normalization at the comparison scale.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The singleton denominator is the real power with exponent `p + 1`. -/
theorem ap_singleton_power_denominator (x p : ℝ) (hx : 0 < x) :
    x * x ^ p = x ^ (p + 1) := by
  rw [Real.rpow_add hx]
  simp [mul_comm]

/-- The quadratic denominator is the real power with exponent `2*p`. -/
theorem ap_quadratic_power_denominator (x p : ℝ) (hx : 0 < x) :
    (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [show (2 : ℝ) * p = p * 2 by ring, Real.rpow_mul hx.le]
  norm_num

/-- The capacity factor in the quadratic envelope leaves exponent `2*p - 2`. -/
theorem ap_quadratic_capacity_power (x p : ℝ) (hx : 0 < x) :
    x ^ 2 / (x ^ p) ^ 2 = 1 / x ^ (2 * p - 2) := by
  rw [ap_quadratic_power_denominator x p hx]
  have htwo : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    calc
      x ^ (2 : ℝ) = x ^ ((2 : ℕ) : ℝ) := by norm_num
      _ = x ^ (2 : ℕ) := Real.rpow_natCast x 2
  rw [← htwo]
  exact ap_normalize_reciprocal_power x 2 (2 * p) hx

end
end NRRGProportionalCutoff
