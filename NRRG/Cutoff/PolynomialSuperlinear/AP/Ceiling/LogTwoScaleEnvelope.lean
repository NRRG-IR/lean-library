import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.LogUniformEnvelope

/-!
# Linear and quadratic logarithmic envelopes at the polynomial ceiling

Both logarithmic factors appearing in the compact AP second-moment bound
are now controlled by a single constant depending only on `p`.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The unsquared logarithmic factor at the polynomial ceiling is
bounded by a constant multiple of `1 + log C`. -/
theorem ap_polynomial_ceil_log_uniform (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    1 + Real.log (Nat.ceil (C ^ p) : ℝ) ≤
      (1 + Real.log 2 + p) * (1 + Real.log C) := by
  have hpow : 1 ≤ C ^ p := Real.one_le_rpow hC hp
  obtain ⟨_, hupper⟩ := ap_polynomial_ceil_sandwich C p hC hp
  have hceil : (1 : ℝ) ≤ (Nat.ceil (C ^ p) : ℝ) := by
    exact le_trans hpow (Nat.le_ceil (C ^ p))
  have htwo : 0 < 2 * C ^ p := by positivity
  have hlog : Real.log (Nat.ceil (C ^ p) : ℝ) ≤
      Real.log (2 * C ^ p) := Real.log_le_log (by linarith) hupper
  rw [ap_twice_power_log_identity C p (by linarith)] at hlog
  have huniform := ap_affine_log_le_uniform_envelope C p hC hp
  linarith

/-- Both logarithmic factors needed by the finite AP envelope, with
one common fixed coefficient depending on the cutoff exponent. -/
theorem ap_polynomial_ceil_log_both_uniform (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ) ≤
      (1 + Real.log 2 + p) * (1 + Real.log C)) ∧
    ((1 + Real.log (Nat.ceil (C ^ p) : ℝ)) ^ 2 ≤
      (1 + Real.log 2 + p) ^ 2 * (1 + Real.log C) ^ 2) := by
  exact ⟨ap_polynomial_ceil_log_uniform C p hC hp,
    ap_polynomial_ceil_log_sq_uniform C p hC hp⟩

end
end NRRGProportionalCutoff
