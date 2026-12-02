import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.FiniteTailIntegralComparison

/-! # Infinite Tail Bounds -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Negative powers vanish along natural cutoffs in the supercritical regime. -/
theorem principal_harmonic_supercritical_power_tendsto_zero
    (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
  have h := principal_harmonic_inverse_power_tendsto_zero (2 - s) (by linarith)
  have he : 1 - (2 - s) = -(1 - s) := by ring
  rw [he] at h
  have hf : (fun N : ℕ => 1 / (N : ℝ) ^ (-(1 - s))) =
      (fun N : ℕ => (N : ℝ) ^ (1 - s)) := by
    funext N
    rw [Real.rpow_neg (by positivity : 0 ≤ (N : ℝ))]
    simp
  rw [hf] at h
  exact h

/-- The shifted negative power has the same zero limit. -/
theorem principal_harmonic_supercritical_shifted_power_tendsto_zero
    (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun N : ℕ => N + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with N hN
    omega
  simpa only [Function.comp_def] using
    (principal_harmonic_supercritical_power_tendsto_zero s hs).comp hshift

/-- Sharp infinite-tail bounds obtained by passing to the limit in the finite comparison. -/
theorem principal_harmonic_supercritical_infinite_tail_bounds
    (s : ℝ) (hs : 1 < s) (K : ℕ) (hK : 1 ≤ K) :
    ((K + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1) ≤
      (⨆ N : ℕ, harmonic N s) - harmonic K s ∧
    (⨆ N : ℕ, harmonic N s) - harmonic K s ≤
      (K : ℝ) ^ (1 - s) / (s - 1) := by
  have hz := principal_harmonic_supercritical_power_tendsto_zero s hs
  have hzs := principal_harmonic_supercritical_shifted_power_tendsto_zero s hs
  have hm := (principal_harmonic_supercritical_tendsto s hs).sub_const (harmonic K s)
  have hl : Tendsto
      (fun N : ℕ => (((K + 1 : ℕ) : ℝ) ^ (1 - s) -
        ((N + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1)) atTop
      (𝓝 (((K + 1 : ℕ) : ℝ) ^ (1 - s) / (s - 1))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hzs).div_const (s - 1)
  have hu : Tendsto
      (fun N : ℕ => ((K : ℝ) ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (s - 1))
      atTop (𝓝 ((K : ℝ) ^ (1 - s) / (s - 1))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hz).div_const (s - 1)
  constructor
  · apply le_of_tendsto_of_tendsto hl hm
    filter_upwards [eventually_ge_atTop K] with N hKN
    exact (principal_harmonic_supercritical_finite_tail_bounds s hs K N hK hKN).1
  · apply le_of_tendsto_of_tendsto hm hu
    filter_upwards [eventually_ge_atTop K] with N hKN
    exact (principal_harmonic_supercritical_finite_tail_bounds s hs K N hK hKN).2

end
end NRRGProportionalCutoff
