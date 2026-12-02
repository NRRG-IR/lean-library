import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.SubcriticalAsymptotics

/-! # First Critical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The half-exponent harmonic normalization squares to K. -/
theorem principal_concentration_half_power_identity
    (K : ℕ) (hK : 1 ≤ K) :
    ((K : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 = (K : ℝ) := by
  have h := principal_concentration_subcritical_power_identity (1 / 2) K hK
  norm_num at h ⊢; exact h

/-- Exact normalization at the first critical concentration boundary. -/
theorem principal_concentration_first_critical_normalization
    (K : ℕ) (hK : 2 ≤ K) :
    (harmonic K 1 / Real.log (K : ℝ)) /
        (harmonic K (1 / 2) / (K : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 =
      ((K : ℝ) / Real.log (K : ℝ)) *
        (harmonic K 1 / (harmonic K (1 / 2)) ^ 2) := by
  have hK1 : 1 ≤ K := by omega
  have hk : 0 < (K : ℝ) := by positivity
  have hl : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hh : 0 < harmonic K (1 / 2) := principal_harmonic_pos K _ hK1
  rw [div_pow, principal_concentration_half_power_identity K hK1]
  field_simp [ne_of_gt hk, ne_of_gt hl, ne_of_gt hh]

/-- Exact logarithmically corrected concentration constant at s = 1/2. -/
theorem principal_concentration_first_critical_asymptotic :
    Tendsto (fun K : ℕ => ((K : ℝ) / Real.log (K : ℝ)) *
      (harmonic K 1 / (harmonic K (1 / 2)) ^ 2))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  have hd := principal_harmonic_subcritical_asymptotic (1 / 2) (by norm_num) (by norm_num)
  have hn := principal_harmonic_critical_asymptotic
  have hpos : 0 < (1 / (1 - (1 / 2 : ℝ))) ^ 2 := by norm_num
  have hlim := hn.div (hd.pow 2) (ne_of_gt hpos)
  have heq : (1 : ℝ) / (1 / (1 - (1 / 2 : ℝ))) ^ 2 = 1 / 4 := by norm_num
  rw [heq] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
  exact principal_concentration_first_critical_normalization K hK

end
end NRRGProportionalCutoff
