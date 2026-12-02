import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ReciprocalPowerIntegralIdentity

/-! # Normalized Bounds -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Quantitative normalized harmonic sandwich in the subcritical regime. -/
theorem principal_harmonic_normalized_bounds
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1)
    (K : ℕ) (hK : 1 ≤ K) :
    1 - 1 / (K : ℝ) ^ (1 - s) ≤
      (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) ∧
    (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) ≤
      1 - s / (K : ℝ) ^ (1 - s) := by
  have ht : 0 < 1 - s := by linarith
  have hk : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hp : 0 < (K : ℝ) ^ (1 - s) := Real.rpow_pos_of_pos hk _
  have hcast : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show K ≤ K + 1 by omega)
  have hpow : (K : ℝ) ^ (1 - s) ≤ ((K + 1 : ℕ) : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow (le_of_lt hk) hcast (le_of_lt ht)
  have h := principal_harmonic_power_integral_sandwich_unconditional
    s hs (ne_of_lt hs1) K hK
  have hlo := (div_le_iff₀ ht).mp h.1
  have hhi : harmonic K s - 1 ≤ ((K : ℝ) ^ (1 - s) - 1) / (1 - s) := by
    linarith [h.2]
  have hhi' := (le_div_iff₀ ht).mp hhi
  have hL : (K : ℝ) ^ (1 - s) - 1 ≤ (1 - s) * harmonic K s := by
    calc
      (K : ℝ) ^ (1 - s) - 1 ≤ ((K + 1 : ℕ) : ℝ) ^ (1 - s) - 1 := by linarith
      _ ≤ harmonic K s * (1 - s) := hlo
      _ = (1 - s) * harmonic K s := mul_comm _ _
  have hU : (1 - s) * harmonic K s ≤ (K : ℝ) ^ (1 - s) - s := by
    nlinarith [hhi']
  constructor
  · calc
      1 - 1 / (K : ℝ) ^ (1 - s) = ((K : ℝ) ^ (1 - s) - 1) / (K : ℝ) ^ (1 - s) := by
        rw [sub_div, div_self (ne_of_gt hp)]
      _ ≤ (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) :=
        div_le_div_of_nonneg_right hL (le_of_lt hp)
  · calc
      (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) ≤ ((K : ℝ) ^ (1 - s) - s) / (K : ℝ) ^ (1 - s) :=
        div_le_div_of_nonneg_right hU (le_of_lt hp)
      _ = 1 - s / (K : ℝ) ^ (1 - s) := by
        rw [sub_div, div_self (ne_of_gt hp)]

/-- Explicit two-sided bound on the normalized harmonic deficit. -/
theorem principal_harmonic_normalized_deficit_bounds
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1)
    (K : ℕ) (hK : 1 ≤ K) :
    s / (K : ℝ) ^ (1 - s) ≤
      1 - (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) ∧
    1 - (1 - s) * harmonic K s / (K : ℝ) ^ (1 - s) ≤
      1 / (K : ℝ) ^ (1 - s) := by
  have h := principal_harmonic_normalized_bounds s hs hs1 K hK
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

end
end NRRGProportionalCutoff
