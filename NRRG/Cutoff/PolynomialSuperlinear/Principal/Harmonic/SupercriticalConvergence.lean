import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.CriticalAsymptotics
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ReciprocalPowerIntegralIdentity

/-! # Supercritical Convergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Uniform finite bound in the supercritical regime, including K = 0. -/
theorem principal_harmonic_supercritical_upper_bound
    (s : ℝ) (hs : 1 < s) (K : ℕ) :
    harmonic K s ≤ 1 + 1 / (s - 1) := by
  have hd : 0 < s - 1 := by linarith
  cases K with
  | zero =>
      have hp : 0 ≤ (1 : ℝ) / (s - 1) := by positivity
      simpa [harmonic] using (show (0 : ℝ) ≤ 1 + 1 / (s - 1) by linarith)
  | succ k =>
      have h := (principal_harmonic_power_integral_sandwich_unconditional
        s (by linarith) (by linarith) (k + 1) (by omega)).2
      have hp : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - s) :=
        Real.rpow_nonneg (by positivity) _
      calc
        harmonic (k + 1) s ≤
            1 + (((k + 1 : ℕ) : ℝ) ^ (1 - s) - 1) / (1 - s) := h
        _ = 1 + (1 - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
          have hne : 1 - s ≠ 0 := by linarith
          field_simp [hne, ne_of_gt hd]; ring
        _ ≤ 1 + 1 / (s - 1) := by
          have hfrac :
              (1 - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤
                1 / (s - 1) :=
            div_le_div_of_nonneg_right (by linarith) hd.le
          linarith [hfrac]

/-- The range of supercritical harmonic partial sums is bounded above. -/
theorem principal_harmonic_supercritical_bddAbove
    (s : ℝ) (hs : 1 < s) :
    BddAbove (Set.range (fun K : ℕ => harmonic K s)) := by
  refine ⟨1 + 1 / (s - 1), ?_⟩
  rintro _ ⟨K, rfl⟩
  exact principal_harmonic_supercritical_upper_bound s hs K

/-- The finite limit is the supremum of the partial sums. -/
theorem principal_harmonic_supercritical_tendsto
    (s : ℝ) (hs : 1 < s) :
    Tendsto (fun K : ℕ => harmonic K s) atTop
      (𝓝 (⨆ K : ℕ, harmonic K s)) := by
  exact tendsto_atTop_ciSup (principal_harmonic_mono_cutoff s)
    (principal_harmonic_supercritical_bddAbove s hs)

/-- The supremum lies between one and the uniform integral bound. -/
theorem principal_harmonic_supercritical_limit_bounds
    (s : ℝ) (hs : 1 < s) :
    1 ≤ (⨆ K : ℕ, harmonic K s) ∧
      (⨆ K : ℕ, harmonic K s) ≤ 1 + 1 / (s - 1) := by
  constructor
  · have h := le_ciSup (principal_harmonic_supercritical_bddAbove s hs) 1
    have hone : harmonic 1 s = 1 := by
      rw [principal_harmonic_succ 0 s]
      simp [harmonic]
    rw [hone] at h
    exact h
  · exact ciSup_le (fun K => principal_harmonic_supercritical_upper_bound s hs K)

end
end NRRGProportionalCutoff
