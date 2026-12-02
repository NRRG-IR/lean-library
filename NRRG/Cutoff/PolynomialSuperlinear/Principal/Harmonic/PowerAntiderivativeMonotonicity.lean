import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.PowerIntegralBridge

/-!
# Monotonicity of the power antiderivative

For `0 ≤ s < 1`, the discrete power antiderivative
`F_s(n) = n^(1-s)/(1-s)` is nondecreasing. This is an unconditional
analytic property of the specific antiderivative used in the preceding
integral-comparison bridge. It does not yet establish the sharper
adjacent-interval secant inequalities.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The exponent of the power antiderivative is nonnegative in the
subcritical range. -/
theorem principal_power_antiderivative_exponent_nonneg
    {s : ℝ} (hs : s < 1) : 0 ≤ 1 - s := by
  linarith

/-- The denominator of the power antiderivative is positive in the
subcritical range. -/
theorem principal_power_antiderivative_denominator_pos
    {s : ℝ} (hs : s < 1) : 0 < 1 - s := by
  linarith

/-- Monotonicity of the natural-index power antiderivative for `s < 1`. -/
theorem principal_power_antiderivative_mono
    {s : ℝ} (hs : s < 1) :
    Monotone (principal_power_antiderivative s) := by
  intro a b hab
  unfold principal_power_antiderivative
  apply div_le_div_of_nonneg_right
  · apply Real.rpow_le_rpow
    · exact Nat.cast_nonneg _
    · exact_mod_cast hab
    · exact principal_power_antiderivative_exponent_nonneg hs
  · exact le_of_lt (principal_power_antiderivative_denominator_pos hs)

/-- Every forward step of the power antiderivative is nonnegative
in the subcritical range. -/
theorem principal_power_antiderivative_step_nonneg
    {s : ℝ} (hs : s < 1) (n : ℕ) :
    0 ≤ principal_power_antiderivative s (n + 2) -
      principal_power_antiderivative s (n + 1) := by
  have h := principal_power_antiderivative_mono hs
    (Nat.le_succ (n + 1))
  linarith

end
end NRRGProportionalCutoff
