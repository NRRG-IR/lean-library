import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.Bounds

/-!
# Linearizing the logarithm at a polynomial ceiling cutoff

This module replaces the logarithm of the real upper cutoff `2 * C ^ p`
with an affine expression in `Real.log C`. The result is finite and
pointwise; no asymptotic limit is claimed here.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The logarithm of twice a positive real power is affine in `log C`. -/
theorem ap_twice_power_log_identity (C p : ℝ) (hC : 0 < C) :
    Real.log (2 * C ^ p) = Real.log 2 + p * Real.log C := by
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (ne_of_gt (Real.rpow_pos_of_pos hC p)), Real.log_rpow hC]

/-- The squared logarithmic envelope at the natural ceiling of `C ^ p`
is bounded by an explicit expression affine in `log C` before squaring. -/
theorem ap_polynomial_ceil_log_sq_linearized (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ)) ^ 2 ≤
      (1 + Real.log 2 + p * Real.log C) ^ 2 := by
  calc
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ)) ^ 2 ≤
        (1 + Real.log (2 * C ^ p)) ^ 2 :=
      ap_polynomial_ceil_log_sq_bound C p hC hp
    _ = (1 + Real.log 2 + p * Real.log C) ^ 2 := by
      rw [ap_twice_power_log_identity C p (by linarith)]
      ring

end
end NRRGProportionalCutoff
