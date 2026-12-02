import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.UnconditionalLogarithmicBoundedness

/-! # Unconditional Asymptotic Optimality -/

namespace NRRGProportionalCutoff

open Filter Topology

noncomputable section

/-- Global optimality for arbitrary real exponent trajectories. -/
theorem principal_unconditional_asymptotic_optimality_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) ↔
    Tendsto (fun C : ℕ => (s C - principalCanonicalEquilibriumExponent p) *
      Real.log (C : ℝ)) atTop (𝓝 (principalLogarithmicEquilibrium p)) := by
  constructor
  · intro hF
    have hs := principal_finite_moment_tendsto_canonical p hp s _ hF
    exact (principal_logarithmic_asymptotic_optimality_iff p hp s hs).1 hF
  · intro ht
    exact principal_logarithmic_profile_intrinsic_asymptotic p hp s _ ht

/-- Optimality expressed using the explicit minimum coefficient. -/
theorem principal_unconditional_explicit_optimality_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop
      (𝓝 ((p / 3) * (3 * principalLogarithmicDiagonalCoefficient p / (p - 1)) ^
        ((p - 1) / p))) ↔
    Tendsto (fun C : ℕ => (s C - principalCanonicalEquilibriumExponent p) *
      Real.log (C : ℝ)) atTop (𝓝 (principalLogarithmicEquilibrium p)) := by
  rw [← principal_logarithmic_equilibrium_minimum_coefficient p hp]
  exact principal_unconditional_asymptotic_optimality_iff p hp s

/-- Optimality is equivalence to the refined trajectory at logarithmic scale. -/
theorem principal_unconditional_refined_optimality_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) ↔
    Tendsto (fun C : ℕ => (s C - principalRefinedTrajectory p C) *
      Real.log (C : ℝ)) atTop (𝓝 0) := by
  rw [principal_unconditional_asymptotic_optimality_iff p hp s]
  let t := principalLogarithmicEquilibrium p
  let q := principalCanonicalEquilibriumExponent p
  have he : ∀ᶠ C : ℕ in atTop,
      (s C - principalRefinedTrajectory p C) * Real.log (C : ℝ) =
        (s C - q) * Real.log (C : ℝ) - t := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
    have hd := principal_logarithmic_trajectory_displacement p t C hC
    change (principalRefinedTrajectory p C - q) * Real.log (C : ℝ) = t at hd
    rw [← hd]
    ring
  have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  change Tendsto (fun C : ℕ => (s C - q) * Real.log (C : ℝ)) atTop (𝓝 t) ↔ _
  constructor
  · intro ht
    have hh : Tendsto (fun C : ℕ => (s C - q) * Real.log (C : ℝ) - t)
        atTop (𝓝 0) := by
      simpa only [Pi.sub_def, sub_self] using ht.sub hc
    have he' : ∀ᶠ C : ℕ in atTop,
        (s C - q) * Real.log (C : ℝ) - t =
          (s C - principalRefinedTrajectory p C) * Real.log (C : ℝ) := by
      filter_upwards [he] with C hC
      exact Eq.symm hC
    exact Filter.Tendsto.congr' he' hh
  · intro ht
    have hh := Filter.Tendsto.congr' he ht
    have ha := hh.add hc
    simpa only [Pi.add_def, sub_add_cancel, zero_add] using ha

end
end NRRGProportionalCutoff
