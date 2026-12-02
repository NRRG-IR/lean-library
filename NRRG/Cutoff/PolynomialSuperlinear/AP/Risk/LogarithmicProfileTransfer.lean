import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.UnconditionalAsymptoticOptimality
import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.OriginalMSETransfer

/-! Transfer the intrinsic logarithmic profile and refined equilibrium to the
original finiteMSE using the established AP negligibility and Young transfer.
This module proves sufficiency; reverse risk-to-moment transfer is separate. -/

namespace NRRGProportionalCutoff
open Filter Topology
noncomputable section

/-- Every finite logarithmic displacement realizes the same profile for MSE. -/
theorem polynomial_finiteMSE_logarithmic_profile_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (t : ℝ)
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C))
      atTop (𝓝 (principalLogarithmicProfile p t)) := by
  exact polynomial_finiteMSE_tendsto_of_principal p hp s _
    (principal_logarithmic_profile_intrinsic_asymptotic p hp s t ht)

/-- Every trajectory equivalent to the refined equilibrium attains its MSE limit. -/
theorem polynomial_finiteMSE_tendsto_of_refined_equivalence
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto (fun C : ℕ =>
      (s C - principalRefinedTrajectory p C) * Real.log (C : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) := by
  exact polynomial_finiteMSE_tendsto_of_principal p hp s _
    ((principal_unconditional_refined_optimality_iff p hp s).2 hs)

/-- The explicit refined trajectory realizes the closed-form coefficient. -/
theorem polynomial_finiteMSE_refined_trajectory_explicit_limit
    (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (principalRefinedTrajectory p C))
      atTop (𝓝 ((p / 3) * (3 * principalLogarithmicDiagonalCoefficient p /
        (p - 1)) ^ ((p - 1) / p))) := by
  rw [← principal_logarithmic_equilibrium_minimum_coefficient p hp]
  apply polynomial_finiteMSE_tendsto_of_refined_equivalence p hp
  simpa only [sub_self, zero_mul] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end
end NRRGProportionalCutoff
