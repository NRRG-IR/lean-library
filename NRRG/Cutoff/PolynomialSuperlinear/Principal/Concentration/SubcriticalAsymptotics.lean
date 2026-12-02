import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ZetaIdentification

/-! # Subcritical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The squared harmonic normalization has one extra power of K. -/
theorem principal_concentration_subcritical_power_identity
    (s : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ((K : ℝ) ^ (1 - s)) ^ 2 =
      (K : ℝ) * (K : ℝ) ^ (1 - 2 * s) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  calc
    ((K : ℝ) ^ (1 - s)) ^ 2 = (K : ℝ) ^ ((1 - s) + (1 - s)) := by
      rw [pow_two, Real.rpow_add hk]
    _ = (K : ℝ) ^ (1 + (1 - 2 * s)) := by
      rw [show (1 - s) + (1 - s) = 1 + (1 - 2 * s) by ring]
    _ = (K : ℝ) * (K : ℝ) ^ (1 - 2 * s) := by
      rw [Real.rpow_add hk, Real.rpow_one]

/-- Exact finite-cutoff normalization of the concentration quotient. -/
theorem principal_concentration_subcritical_normalization
    (s : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    (harmonic K (2 * s) / (K : ℝ) ^ (1 - 2 * s)) /
        (harmonic K s / (K : ℝ) ^ (1 - s)) ^ 2 =
      (K : ℝ) * (harmonic K (2 * s) / (harmonic K s) ^ 2) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have ha : 0 < (K : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hk _
  have hb : 0 < (K : ℝ) ^ (1 - 2 * s) := Real.rpow_pos_of_pos hk _
  have hh : 0 < harmonic K s := principal_harmonic_pos K s hK
  rw [div_pow, principal_concentration_subcritical_power_identity s K hK]
  field_simp [ne_of_gt hk, ne_of_gt hb, ne_of_gt hh]

/-- Exact inverse-linear concentration asymptotics for 0 ≤ s < 1/2. -/
theorem principal_concentration_subcritical_asymptotic
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s < 1 / 2) :
    Tendsto (fun K : ℕ => (K : ℝ) *
      (harmonic K (2 * s) / (harmonic K s) ^ 2))
      atTop (𝓝 ((1 - s) ^ 2 / (1 - 2 * s))) := by
  have h1 : s < 1 := by linarith
  have h2 : 2 * s < 1 := by linarith
  have hn := principal_harmonic_subcritical_asymptotic (2 * s) (by linarith) h2
  have hd := principal_harmonic_subcritical_asymptotic s hs h1
  have hpos : 0 < 1 / (1 - s) := by
    exact div_pos (by norm_num) (by linarith)
  have hlim := hn.div (hd.pow 2) (ne_of_gt (sq_pos_of_pos hpos))
  have heq : (1 / (1 - 2 * s)) / (1 / (1 - s)) ^ 2 =
      (1 - s) ^ 2 / (1 - 2 * s) := by
    have ha : 1 - s ≠ 0 := by linarith
    have hb : 1 - 2 * s ≠ 0 := by linarith
    field_simp [ha, hb]
  rw [heq] at hlim
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  exact principal_concentration_subcritical_normalization s K hK

end
end NRRGProportionalCutoff
