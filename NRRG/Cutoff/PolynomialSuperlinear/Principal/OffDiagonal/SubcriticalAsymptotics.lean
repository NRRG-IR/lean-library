import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.AmplificationRelativeDensity
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.CoefficientPurePower

/-! # Subcritical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact normalization of the unscaled off-diagonal contribution. -/
theorem principal_offDiagonal_subcritical_normalization
    (p s : ℝ) (C : ℕ) (hC : 1 ≤ C) :
    let K := Nat.ceil ((C : ℝ) ^ p)
    (harmonic K s / ((C : ℝ) ^ ((p - 1) * (1 - s)) * harmonic C s)) ^ 2 *
      (((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) /
        (C : ℝ) ^ (2 - 2 * p)) =
    (C : ℝ) ^ (2 * s * (p - 1)) *
      ((harmonic K s / harmonic C s) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1)))) := by
  dsimp only
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hh := principal_harmonic_pos C s hC
  have ha := Real.rpow_pos_of_pos hc ((p - 1) * (1 - s))
  have hb := Real.rpow_pos_of_pos hc (2 - 2 * p)
  have he : (C : ℝ) ^ (2 * s * (p - 1)) *
      ((C : ℝ) ^ ((p - 1) * (1 - s))) ^ 2 *
      (C : ℝ) ^ (2 - 2 * p) = 1 := by
    rw [pow_two, ← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_add hc]
    have h : 2 * s * (p - 1) + ((p - 1) * (1 - s) + (p - 1) * (1 - s)) + (2 - 2 * p) = 0 := by ring
    rw [h, Real.rpow_zero]
  -- Keep the pair coefficient opaque: its denominator need not be nonzero.
  generalize (C : ℝ) * ((C : ℝ) - 1) /
    (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) * ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1)) = b
  have he' : (C : ℝ) ^ (2 * s * (p - 1)) =
      1 / (((C : ℝ) ^ ((p - 1) * (1 - s))) ^ 2 * (C : ℝ) ^ (2 - 2 * p)) := by
    apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 (ne_of_gt ha)) (ne_of_gt hb))).2
    calc
      _ = (C : ℝ) ^ (2 * s * (p - 1)) *
          ((C : ℝ) ^ ((p - 1) * (1 - s))) ^ 2 * (C : ℝ) ^ (2 - 2 * p) := by ring
      _ = 1 := he
  rw [he']
  field_simp [ne_of_gt hh, ne_of_gt ha, ne_of_gt hb]

/-- Exact off-diagonal asymptotics for every fixed subcritical exponent. -/
theorem principal_offDiagonal_subcritical_asymptotic
    (p s : ℝ) (hp : 1 < p) (hs : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (2 * s * (p - 1)) *
      ((harmonic (Nat.ceil ((C : ℝ) ^ p)) s / harmonic C s) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))))) atTop (𝓝 (1 / 3)) := by
  have ha := principal_harmonic_amplification_subcritical_asymptotic p s (by linarith) hs hs1
  have hb := polynomial_offDiagonal_pure_power_tendsto_third p hp
  have hm := (ha.mul ha).mul hb
  simp only [one_mul] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  simpa only [pow_two] using principal_offDiagonal_subcritical_normalization p s C hC

end
end NRRGProportionalCutoff
