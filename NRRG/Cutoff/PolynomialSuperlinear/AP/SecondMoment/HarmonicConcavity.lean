import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicMonotonicity

/-!
# Discrete concavity of the cutoff harmonic sum

The harmonic increments are positive and decreasing.  This gives an exact
finite concavity inequality, without relying on logarithms or asymptotics.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Consecutive harmonic increments decrease strictly. -/
theorem apCutoffHarmonic_increment_strict_antitone (K : ℕ) :
    apCutoffHarmonic (K + 2) - apCutoffHarmonic (K + 1) <
      apCutoffHarmonic (K + 1) - apCutoffHarmonic K := by
  rw [show K + 2 = (K + 1) + 1 by omega]
  rw [apCutoffHarmonic_succ (K + 1), apCutoffHarmonic_succ K]
  have h₁ : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h₂ : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hfrac : (1 : ℝ) / ((K : ℝ) + 2) < 1 / ((K : ℝ) + 1) := by
    apply (div_lt_div_iff₀ h₂ h₁).2
    norm_num
  have hden : ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) + 2 := by
    push_cast
    ring
  rw [hden]
  linarith only [hfrac]

/-- The harmonic sequence is strictly concave in the discrete sense. -/
theorem apCutoffHarmonic_strict_concave_step (K : ℕ) :
    apCutoffHarmonic (K + 2) + apCutoffHarmonic K <
      2 * apCutoffHarmonic (K + 1) := by
  have h := apCutoffHarmonic_increment_strict_antitone K
  linarith

/-- Non-strict midpoint concavity, convenient for later estimates. -/
theorem apCutoffHarmonic_midpoint_le (K : ℕ) :
    apCutoffHarmonic (K + 2) + apCutoffHarmonic K ≤
      2 * apCutoffHarmonic (K + 1) := by
  exact le_of_lt (apCutoffHarmonic_strict_concave_step K)

end
end NRRGProportionalCutoff
