import NRRG.Cutoff.PolynomialSuperlinear.Principal.Concentration.FirstCriticalAsymptotics

/-! # Intermediate Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Squared normalization expressed as a single real power. -/
theorem principal_concentration_intermediate_power_identity
    (s : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ((K : ℝ) ^ (1 - s)) ^ 2 = (K : ℝ) ^ (2 * (1 - s)) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  rw [pow_two, ← Real.rpow_add hk]
  congr 1; ring

/-- Exact normalization, valid for every real exponent and positive cutoff. -/
theorem principal_concentration_intermediate_normalization
    (s : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    harmonic K (2 * s) / (harmonic K s / (K : ℝ) ^ (1 - s)) ^ 2 =
      (K : ℝ) ^ (2 * (1 - s)) *
        (harmonic K (2 * s) / (harmonic K s) ^ 2) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have ha : 0 < (K : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hk _
  have hh : 0 < harmonic K s := principal_harmonic_pos K s hK
  rw [← principal_concentration_intermediate_power_identity s K hK]
  field_simp [ne_of_gt ha, ne_of_gt hh]

/-- Exact intermediate concentration asymptotics for 1/2 < s < 1. -/
theorem principal_concentration_intermediate_asymptotic
    (s : ℝ) (hs : 1 / 2 < s) (hs1 : s < 1) :
    Tendsto (fun K : ℕ => (K : ℝ) ^ (2 * (1 - s)) *
      (harmonic K (2 * s) / (harmonic K s) ^ 2))
      atTop (𝓝 ((1 - s) ^ 2 * realZeta (2 * s))) := by
  have hn := principal_harmonic_supercritical_tendsto_realZeta (2 * s) (by linarith)
  have hd := principal_harmonic_subcritical_asymptotic s (by linarith) hs1
  have hpos : 0 < 1 / (1 - s) := by
    exact div_pos (by norm_num) (by linarith)
  have hlim := hn.div (hd.pow 2) (ne_of_gt (sq_pos_of_pos hpos))
  have heq : realZeta (2 * s) / (1 / (1 - s)) ^ 2 =
      (1 - s) ^ 2 * realZeta (2 * s) := by
    have ha : 1 - s ≠ 0 := by linarith
    field_simp [ha]
  rw [heq] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  exact principal_concentration_intermediate_normalization s K hK

end
end NRRGProportionalCutoff
