import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.LogLinearization

/-!
# Uniform logarithmic envelope at the polynomial ceiling

The affine logarithmic ceiling estimate is controlled by a fixed
coefficient (depending on p) times the original logarithmic envelope.
This prepares the second-moment estimate for the already proved
logarithmic power-decay theorem.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- An affine logarithmic expression is bounded by a positive multiple
of `1 + log C` for `C ≥ 1` and `p ≥ 0`. -/
theorem ap_affine_log_le_uniform_envelope (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    1 + Real.log 2 + p * Real.log C ≤
      (1 + Real.log 2 + p) * (1 + Real.log C) := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have htwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ 1) htwo) hlog]

/-- The logarithmic ceiling envelope is bounded by a squared constant
multiple of `1 + log C`, with no remaining ceiling or `C ^ p` inside
its logarithm. -/
theorem ap_polynomial_ceil_log_sq_uniform (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ)) ^ 2 ≤
      (1 + Real.log 2 + p) ^ 2 * (1 + Real.log C) ^ 2 := by
  have hlin := ap_polynomial_ceil_log_sq_linearized C p hC hp
  have hmono := ap_affine_log_le_uniform_envelope C p hC hp
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have htwo : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hleft : 0 ≤ 1 + Real.log 2 + p * Real.log C := by
    positivity
  have hright : 0 ≤ (1 + Real.log 2 + p) * (1 + Real.log C) := by
    positivity
  have hsq : (1 + Real.log 2 + p * Real.log C) ^ 2 ≤
      ((1 + Real.log 2 + p) * (1 + Real.log C)) ^ 2 := by
    nlinarith
  calc
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ)) ^ 2 ≤
        (1 + Real.log 2 + p * Real.log C) ^ 2 := hlin
    _ ≤ ((1 + Real.log 2 + p) * (1 + Real.log C)) ^ 2 := hsq
    _ = (1 + Real.log 2 + p) ^ 2 * (1 + Real.log C) ^ 2 := by ring

end
end NRRGProportionalCutoff
