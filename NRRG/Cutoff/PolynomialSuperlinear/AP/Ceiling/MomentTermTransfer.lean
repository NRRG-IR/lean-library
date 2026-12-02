import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.DenominatorTransfer

/-!
# Transfer of the two AP second-moment terms at a polynomial ceiling

This module combines the already-verified logarithmic and denominator
bounds, retaining the factored real-power denominators.  Subsequent
modules can normalize these expressions by the target asymptotic scale.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- Transfer the singleton contribution from the ceiling cutoff to its
real-power lower bound. -/
theorem ap_polynomial_ceil_singleton_term_transfer (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ)) /
        (2 * C * (Nat.ceil (C ^ p) : ℝ)) ≤
      ((1 + Real.log 2 + p) * (1 + Real.log C)) /
        (2 * C * C ^ p) := by
  have hCpos : 0 < C := by linarith
  have hpow : 0 < C ^ p := Real.rpow_pos_of_pos hCpos p
  have hceil : C ^ p ≤ (Nat.ceil (C ^ p) : ℝ) :=
    (ap_polynomial_ceil_sandwich C p hC hp).1
  have hlog := ap_polynomial_ceil_log_uniform C p hC hp
  have hlognonneg : 0 ≤ 1 + Real.log (Nat.ceil (C ^ p) : ℝ) := by
    have hk : (1 : ℝ) ≤ (Nat.ceil (C ^ p) : ℝ) :=
      le_trans (Real.one_le_rpow hC hp) hceil
    have := Real.log_nonneg hk
    linarith
  have hden : 2 * C * C ^ p ≤
      2 * C * (Nat.ceil (C ^ p) : ℝ) := by
    exact mul_le_mul_of_nonneg_left hceil (by positivity)
  have hdenpos : 0 < 2 * C * C ^ p := by positivity
  have hdenceilpos : 0 < 2 * C * (Nat.ceil (C ^ p) : ℝ) :=
    lt_of_lt_of_le hdenpos hden
  apply (div_le_div_iff₀ hdenceilpos hdenpos).2
  have hnum : 0 ≤ (1 + Real.log 2 + p) * (1 + Real.log C) :=
    le_trans hlognonneg hlog
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (le_of_lt hdenpos),
    mul_nonneg hnum (sub_nonneg.mpr hden)]

/-- Transfer the quadratic contribution from the ceiling cutoff to its
real-power lower bound. -/
theorem ap_polynomial_ceil_quadratic_term_transfer (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ)) ^ 2 /
        (Nat.ceil (C ^ p) : ℝ) ^ 2 ≤
      ((1 + Real.log 2 + p) ^ 2 * (1 + Real.log C) ^ 2) /
        (C ^ p) ^ 2 := by
  have hCpos : 0 < C := by linarith
  have hpow : 0 < C ^ p := Real.rpow_pos_of_pos hCpos p
  have hceil : C ^ p ≤ (Nat.ceil (C ^ p) : ℝ) :=
    (ap_polynomial_ceil_sandwich C p hC hp).1
  have hnum := ap_polynomial_ceil_log_sq_uniform C p hC hp
  have hden : (C ^ p) ^ 2 ≤ (Nat.ceil (C ^ p) : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((Nat.ceil (C ^ p) : ℝ) - C ^ p)]
  have hdenpos : 0 < (C ^ p) ^ 2 := sq_pos_of_pos hpow
  have hdenceilpos : 0 < (Nat.ceil (C ^ p) : ℝ) ^ 2 :=
    lt_of_lt_of_le hdenpos hden
  apply (div_le_div_iff₀ hdenceilpos hdenpos).2
  have hnum0 : 0 ≤ (1 + Real.log 2 + p) ^ 2 * (1 + Real.log C) ^ 2 := by
    positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hnum) (le_of_lt hdenpos),
    mul_nonneg hnum0 (sub_nonneg.mpr hden)]

end
end NRRGProportionalCutoff
