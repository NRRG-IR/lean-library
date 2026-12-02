import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.MeanAntitone
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.GlobalPowerBounds

/-!
# Finite-cutoff harmonic scaling

For `0 < K ≤ L` and `0 ≤ s`, the harmonic mass amplification from
`K` to `L` is between one and the ratio of the cutoffs.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Cross-multiplied finite-cutoff scaling, without division. -/
theorem principal_harmonic_cutoff_scaling_cross
    (K L : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hK : 0 < K) (hKL : K ≤ L) :
    (K : ℝ) * harmonic L s ≤ (L : ℝ) * harmonic K s := by
  have hmean := principal_harmonic_mean_antitone K L hs hK hKL
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hK hKL)
  have hcross := (div_le_div_iff₀ hLpos hKpos).1 hmean
  simpa only [mul_comm] using hcross

/-- Harmonic mass amplification is bounded by cutoff amplification. -/
theorem principal_harmonic_cutoff_scaling
    (K L : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hK : 0 < K) (hKL : K ≤ L) :
    (1 : ℝ) ≤ harmonic L s / harmonic K s ∧
      harmonic L s / harmonic K s ≤ (L : ℝ) / (K : ℝ) := by
  have hHK : 0 < harmonic K s :=
    principal_harmonic_global_power_positive K hs hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmono : harmonic K s ≤ harmonic L s :=
    principal_harmonic_mono_cutoff s hKL
  constructor
  · exact (le_div_iff₀ hHK).2 (by simpa using hmono)
  · apply (div_le_div_iff₀ hHK hKpos).2
    have hcross := principal_harmonic_cutoff_scaling_cross K L hs hK hKL
    nlinarith [hcross]

end
end NRRGProportionalCutoff
