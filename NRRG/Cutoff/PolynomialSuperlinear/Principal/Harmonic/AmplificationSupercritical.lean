import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.AmplificationCritical
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.SupercriticalAsymptotics

/-! # Amplification Supercritical -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Supercritical harmonic amplification is invariant under any divergent cutoff. -/
theorem principal_harmonic_amplification_supercritical_general
    (s : ℝ) (hs : 1 < s) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun C : ℕ => harmonic (k C) s / harmonic C s)
      atTop (𝓝 1) := by
  have hd := principal_harmonic_supercritical_tendsto_realZeta s hs
  have hn := hd.comp hk
  have hz : 0 < realZeta s := by
    linarith [principal_concentration_realZeta_one_le s hs]
  simpa only [Function.comp_def, Pi.div_def, div_self (ne_of_gt hz)] using
    (hn.div hd (ne_of_gt hz))

/-- Exact supercritical harmonic amplification under positive polynomial cutoffs. -/
theorem principal_harmonic_amplification_supercritical_asymptotic
    (p s : ℝ) (hp : 0 < p) (hs : 1 < s) :
    Tendsto (fun C : ℕ => harmonic (Nat.ceil ((C : ℝ) ^ p)) s /
      harmonic C s) atTop (𝓝 1) := by
  exact principal_harmonic_amplification_supercritical_general s hs
    (fun C : ℕ => Nat.ceil ((C : ℝ) ^ p))
    (principal_polynomial_cutoff_tendsto_atTop p hp)

end
end NRRGProportionalCutoff
