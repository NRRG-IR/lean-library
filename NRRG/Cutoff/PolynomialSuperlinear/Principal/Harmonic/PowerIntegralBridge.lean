import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.IntegralComparisonReduction

/-!
# Power-antiderivative specialization of harmonic integral comparison

This module specializes the proved telescoping reduction to the power
antiderivative. The adjacent-interval secant inequalities are explicit
hypotheses, not axioms or previously proved claims.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The candidate antiderivative of `x ↦ x ^ (-s)` for `s ≠ 1`,
    restricted to natural-number arguments. -/
def principal_power_antiderivative (s : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (1 - s) / (1 - s)

/-- A fully proved specialization of the discrete integral comparison.
    Its remaining analytic inputs are precisely the two adjacent-interval
    secant inequalities for the power antiderivative. -/
theorem principal_harmonic_power_integral_bridge
    (s : ℝ)
    (hlower : ∀ n : ℕ,
      principal_power_antiderivative s (n + 2) -
        principal_power_antiderivative s (n + 1) ≤
        ((n + 1 : ℕ) : ℝ) ^ (-s))
    (hupper : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) ^ (-s) ≤
        principal_power_antiderivative s (n + 2) -
          principal_power_antiderivative s (n + 1))
    (K : ℕ) (hK : 1 ≤ K) :
    principal_power_antiderivative s (K + 1) -
        principal_power_antiderivative s 1 ≤ harmonic K s ∧
      harmonic K s ≤
        1 + principal_power_antiderivative s K -
          principal_power_antiderivative s 1 := by
  exact principal_harmonic_integral_comparison_of_steps
    s (principal_power_antiderivative s) hlower hupper K hK

/-- The sharp finite harmonic sandwich, conditional only on the
    explicit adjacent-interval power inequalities. -/
theorem principal_harmonic_power_integral_sandwich
    (s : ℝ) (_hs : s ≠ 1)
    (hlower : ∀ n : ℕ,
      principal_power_antiderivative s (n + 2) -
        principal_power_antiderivative s (n + 1) ≤
        ((n + 1 : ℕ) : ℝ) ^ (-s))
    (hupper : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) ^ (-s) ≤
        principal_power_antiderivative s (n + 2) -
          principal_power_antiderivative s (n + 1))
    (K : ℕ) (hK : 1 ≤ K) :
    (((K + 1 : ℕ) : ℝ) ^ (1 - s) - 1) / (1 - s) ≤ harmonic K s ∧
      harmonic K s ≤ 1 + (((K : ℕ) : ℝ) ^ (1 - s) - 1) / (1 - s) := by
  have h := principal_harmonic_power_integral_bridge s hlower hupper K hK
  constructor
  · simpa [principal_power_antiderivative, sub_div] using h.1
  · have hright := h.2
    simp only [principal_power_antiderivative] at hright
    convert hright using 1; simp [sub_div]; ring

end
end NRRGProportionalCutoff
