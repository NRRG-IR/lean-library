import NRRG.Cutoff.PolynomialSuperlinear.Principal.Diagonal.VaryingAsymptotics

/-! # Varying Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Moving-exponent off-diagonal asymptotics throughout the open subcritical regime. -/
theorem principal_offDiagonal_varying_subcritical_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (a : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (2 * s C * (p - 1)) *
      ((harmonic (Nat.ceil ((C : ℝ) ^ p)) (s C) / harmonic C (s C)) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) /
          (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
            ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1))))) atTop (𝓝 (1 / 3)) := by
  have hA := principal_harmonic_varying_amplification_subcritical
    p (by linarith) s a ha ha1 hs
  have hB := polynomial_offDiagonal_pure_power_tendsto_third p hp
  have hm := (hA.mul hA).mul hB
  simp only [one_mul] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  simpa only [pow_two] using principal_offDiagonal_subcritical_normalization p (s C) C hC

end
end NRRGProportionalCutoff
