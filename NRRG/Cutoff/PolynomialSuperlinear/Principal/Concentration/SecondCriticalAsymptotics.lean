import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.IntermediateAsymptotics

/-! # Second Critical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact logarithmic normalization at the second critical boundary. -/
theorem principal_concentration_second_critical_normalization
    (K : ℕ) (hK : 2 ≤ K) :
    harmonic K 2 / (harmonic K 1 / Real.log (K : ℝ)) ^ 2 =
      (Real.log (K : ℝ)) ^ 2 *
        (harmonic K 2 / (harmonic K 1) ^ 2) := by
  have hk : (1 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 1 < K by omega)
  have hl : 0 < Real.log (K : ℝ) := Real.log_pos hk
  have hh : 0 < harmonic K 1 := principal_harmonic_pos K 1 (by omega)
  field_simp [ne_of_gt hl, ne_of_gt hh]

/-- Exact logarithmic concentration asymptotics at s = 1. -/
theorem principal_concentration_second_critical_asymptotic :
    Tendsto (fun K : ℕ => (Real.log (K : ℝ)) ^ 2 *
      (harmonic K 2 / (harmonic K 1) ^ 2))
      atTop (𝓝 (realZeta 2)) := by
  have hn := principal_harmonic_supercritical_tendsto_realZeta 2 (by norm_num)
  have hd := principal_harmonic_critical_asymptotic
  have hlim := hn.div (hd.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have heq : realZeta 2 / (1 : ℝ) ^ 2 = realZeta 2 := by ring
  rw [heq] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
  exact principal_concentration_second_critical_normalization K hK

end
end NRRGProportionalCutoff
