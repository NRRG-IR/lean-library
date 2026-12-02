import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.SupercriticalAsymptotics
import NRRG.Cutoff.PolynomialSuperlinear.Principal.OffDiagonal.SubcriticalAsymptotics

/-! # Critical Supercritical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Exact normalization of the off-diagonal contribution at positive capacity. -/
theorem principal_offDiagonal_finite_amplification_normalization
    (p s : ℝ) (C : ℕ) (hC : 1 ≤ C) :
    let K := Nat.ceil ((C : ℝ) ^ p)
    (harmonic K s / harmonic C s) ^ 2 *
      (((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) /
        (C : ℝ) ^ (2 - 2 * p)) =
    (C : ℝ) ^ (2 * (p - 1)) *
      ((harmonic K s / harmonic C s) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1)))) := by
  dsimp only
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have he : (2 - 2 * p : ℝ) = -(2 * (p - 1)) := by ring
  rw [he, Real.rpow_neg hc.le, div_inv_eq_mul]
  ring

/-- Transfer any finite amplification limit to the normalized pair moment. -/
theorem principal_offDiagonal_finite_amplification_asymptotic
    (p s L : ℝ) (hp : 1 < p)
    (ha : Tendsto (fun C : ℕ => harmonic (Nat.ceil ((C : ℝ) ^ p)) s /
      harmonic C s) atTop (𝓝 L)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (2 * (p - 1)) *
      ((harmonic (Nat.ceil ((C : ℝ) ^ p)) s / harmonic C s) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))))) atTop (𝓝 (L ^ 2 / 3)) := by
  have hb := polynomial_offDiagonal_pure_power_tendsto_third p hp
  have hm := (ha.mul ha).mul hb
  have he : L * L * (1 / 3 : ℝ) = L ^ 2 / 3 := by ring
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  simpa only [pow_two] using principal_offDiagonal_finite_amplification_normalization p s C hC

/-- Exact critical off-diagonal asymptotics. -/
theorem principal_offDiagonal_critical_asymptotic
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (2 * (p - 1)) *
      ((harmonic (Nat.ceil ((C : ℝ) ^ p)) 1 / harmonic C 1) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))))) atTop (𝓝 (p ^ 2 / 3)) := by
  exact principal_offDiagonal_finite_amplification_asymptotic p 1 p hp
    (principal_harmonic_amplification_critical_asymptotic p (by linarith))

/-- Exact supercritical off-diagonal asymptotics. -/
theorem principal_offDiagonal_supercritical_asymptotic
    (p s : ℝ) (hp : 1 < p) (hs : 1 < s) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (2 * (p - 1)) *
      ((harmonic (Nat.ceil ((C : ℝ) ^ p)) s / harmonic C s) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))))) atTop (𝓝 (1 / 3)) := by
  simpa only [one_pow] using
    (principal_offDiagonal_finite_amplification_asymptotic p s 1 hp
      (principal_harmonic_amplification_supercritical_asymptotic p s (by linarith) hs))

end
end NRRGProportionalCutoff
