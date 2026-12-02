import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.NormalizedBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Subcritical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The reciprocal subcritical power vanishes along natural cutoffs. -/
theorem principal_harmonic_inverse_power_tendsto_zero
    (s : ℝ) (hs1 : s < 1) :
    Tendsto (fun K : ℕ => 1 / (K : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
  have ht : 0 < 1 - s := by linarith
  have hp : Tendsto (fun K : ℕ => (K : ℝ) ^ (1 - s)) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hp)

/-- The normalized harmonic sum converges to one. -/
theorem principal_harmonic_normalized_tendsto_one
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun K : ℕ => (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s))
      atTop (𝓝 1) := by
  have hz := principal_harmonic_inverse_power_tendsto_zero s hs1
  have hl : Tendsto (fun K : ℕ => 1 - 1 / (K : ℝ) ^ (1 - s)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hz :
      Tendsto (fun K : ℕ => (1 : ℝ) - 1 / (K : ℝ) ^ (1 - s)) atTop (𝓝 (1 - 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    exact (principal_harmonic_normalized_bounds s hs hs1 K hK).1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    have h := (principal_harmonic_normalized_bounds s hs hs1 K hK).2
    have hn : 0 ≤ s / (K : ℝ) ^ (1 - s) := by positivity
    linarith

/-- Exact subcritical harmonic asymptotic constant. -/
theorem principal_harmonic_subcritical_asymptotic
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun K : ℕ => harmonic K s / (K : ℝ) ^ (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
  have ht : 1 - s ≠ 0 := by linarith
  have h := (principal_harmonic_normalized_tendsto_one s hs hs1).div_const (1 - s)
  have heq : (fun K : ℕ => (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) / (1 - s)) =
      (fun K : ℕ => harmonic K s / (K : ℝ) ^ (1 - s)) := by
    funext K
    calc
      (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) / (1 - s) =
          (harmonic K s / (K : ℝ) ^ (1 - s) * (1 - s)) / (1 - s) := by ring
      _ = harmonic K s / (K : ℝ) ^ (1 - s) := mul_div_cancel_right₀ _ ht
  rw [heq] at h
  exact h

end
end NRRGProportionalCutoff
