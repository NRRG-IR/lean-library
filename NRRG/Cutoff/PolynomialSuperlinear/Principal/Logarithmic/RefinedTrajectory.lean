import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.BarycentricEquilibrium

/-! # Refined Trajectory -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Explicit realization of an arbitrary finite logarithmic perturbation.
At C = 0 or 1, Lean's totalized division supplies the canonical exponent. -/
def principalLogarithmicTrajectory (p t : ℝ) (C : ℕ) : ℝ :=
  principalCanonicalEquilibriumExponent p + t / Real.log (C : ℝ)

/-- The optimal logarithmic trajectory. -/
def principalRefinedTrajectory (p : ℝ) : ℕ → ℝ :=
  principalLogarithmicTrajectory p (principalLogarithmicEquilibrium p)

/-- Every finite logarithmic trajectory converges to the canonical exponent. -/
theorem principal_logarithmic_trajectory_tendsto (p t : ℝ) :
    Tendsto (principalLogarithmicTrajectory p t) atTop
      (𝓝 (principalCanonicalEquilibriumExponent p)) := by
  have hl : Tendsto (fun C : ℕ => Real.log (C : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun C : ℕ => (Real.log (C : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hl
  have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hs : Tendsto (fun _ : ℕ => principalCanonicalEquilibriumExponent p)
      atTop (𝓝 (principalCanonicalEquilibriumExponent p)) := tendsto_const_nhds
  change Tendsto (fun C : ℕ => principalCanonicalEquilibriumExponent p +
    t / Real.log (C : ℝ)) atTop (𝓝 (principalCanonicalEquilibriumExponent p))
  simpa only [div_eq_mul_inv, Pi.mul_def, Pi.add_def, mul_zero, add_zero]
    using hs.add (hc.mul hi)

/-- Exact realization of the logarithmic displacement at every C >= 2. -/
theorem principal_logarithmic_trajectory_displacement (p t : ℝ) (C : ℕ)
    (hC : 2 ≤ C) :
    (principalLogarithmicTrajectory p t C - principalCanonicalEquilibriumExponent p) *
      Real.log (C : ℝ) = t := by
  have hC' : 1 < (C : ℝ) := by
    exact_mod_cast (show 1 < C by omega)
  have hl := ne_of_gt (Real.log_pos hC')
  unfold principalLogarithmicTrajectory
  rw [add_sub_cancel_left]
  exact div_mul_cancel₀ t hl

/-- The scaled displacement converges to its prescribed value. -/
theorem principal_logarithmic_trajectory_displacement_tendsto (p t : ℝ) :
    Tendsto (fun C : ℕ =>
      (principalLogarithmicTrajectory p t C - principalCanonicalEquilibriumExponent p) *
        Real.log (C : ℝ)) atTop (𝓝 t) := by
  have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  apply Filter.Tendsto.congr' _ hc
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
  exact (principal_logarithmic_trajectory_displacement p t C hC).symm

/-- Every finite profile value is realized by an explicit trajectory. -/
theorem principal_logarithmic_trajectory_asymptotic (p : ℝ) (hp : 1 < p) (t : ℝ) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (principalLogarithmicTrajectory p t))
      atTop (𝓝 (principalLogarithmicProfile p t)) :=
  principal_logarithmic_profile_asymptotic p hp _ t
    (principal_logarithmic_trajectory_tendsto p t)
    (principal_logarithmic_trajectory_displacement_tendsto p t)

/-- The refined trajectory realizes the globally minimal finite profile. -/
theorem principal_refined_trajectory_asymptotic (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (principalRefinedTrajectory p))
      atTop (𝓝 ((p / 3) * (3 * principalLogarithmicDiagonalCoefficient p / (p - 1)) ^
        ((p - 1) / p))) := by
  rw [← principal_logarithmic_equilibrium_minimum_coefficient p hp]
  exact principal_logarithmic_trajectory_asymptotic p hp (principalLogarithmicEquilibrium p)

end
end NRRGProportionalCutoff
