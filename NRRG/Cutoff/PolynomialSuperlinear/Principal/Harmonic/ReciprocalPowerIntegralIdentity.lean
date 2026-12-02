import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ReciprocalPowerUnitIntegralBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Reciprocal Power Integral Identity -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact reciprocal-power integral on every positive ordered interval. -/
theorem principal_reciprocal_power_integral_identity
    (s a b : ℝ) (hs : s ≠ 1) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x ^ (-s)) =
      (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  have hz : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    exact (not_le_of_gt ha) h.1
  have hn : -s ≠ (-1 : ℝ) := by
    intro h
    apply hs
    linarith
  have h := integral_rpow (a := a) (b := b) (r := -s)
    (Or.inr ⟨hn, hz⟩)
  rw [show -s + 1 = 1 - s by ring] at h
  exact h

/-- Identification with the discrete antiderivative increment. -/
theorem principal_reciprocal_power_unit_integral_identity
    (s : ℝ) (hs : s ≠ 1) (n : ℕ) :
    (∫ x in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), x ^ (-s)) =
      principal_power_antiderivative s (n + 2) -
        principal_power_antiderivative s (n + 1) := by
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hab : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n + 1 ≤ n + 2 by omega)
  rw [principal_reciprocal_power_integral_identity s _ _ hs ha hab]
  simp only [principal_power_antiderivative, sub_div]

/-- Both adjacent-interval inequalities, without analytic hypotheses. -/
theorem principal_power_antiderivative_step_bounds
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≠ 1) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) ^ (-s) ≤
      principal_power_antiderivative s (n + 2) -
        principal_power_antiderivative s (n + 1) ∧
    principal_power_antiderivative s (n + 2) -
        principal_power_antiderivative s (n + 1) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  have h := principal_reciprocal_power_unit_integral_bounds s hs n
  rw [principal_reciprocal_power_unit_integral_identity s hs1 n] at h
  exact h

/-- Unconditional sharp finite harmonic integral sandwich. -/
theorem principal_harmonic_power_integral_sandwich_unconditional
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≠ 1)
    (K : ℕ) (hK : 1 ≤ K) :
    (((K + 1 : ℕ) : ℝ) ^ (1 - s) - 1) / (1 - s) ≤ harmonic K s ∧
    harmonic K s ≤ 1 + ((K : ℝ) ^ (1 - s) - 1) / (1 - s) := by
  exact principal_harmonic_power_integral_sandwich s hs1
    (fun n => (principal_power_antiderivative_step_bounds s hs hs1 n).2)
    (fun n => (principal_power_antiderivative_step_bounds s hs hs1 n).1)
    K hK

end
end NRRGProportionalCutoff
