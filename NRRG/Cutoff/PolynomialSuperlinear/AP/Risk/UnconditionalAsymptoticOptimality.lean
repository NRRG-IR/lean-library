import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.UnconditionalLogarithmicBoundedness

/-! # Unconditional Asymptotic Optimality -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Attainment of the minimum logarithmic profile coefficient in the original
MSE is equivalent to convergence to the logarithmic equilibrium. -/
theorem polynomial_finiteMSE_unconditional_asymptotic_optimality_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) ↔
    Tendsto (fun C : ℕ => (s C - principalCanonicalEquilibriumExponent p) *
      Real.log (C : ℝ)) atTop (𝓝 (principalLogarithmicEquilibrium p)) :=
  (polynomial_finiteMSE_tendsto_iff_principal p hp s _).trans
    (principal_unconditional_asymptotic_optimality_iff p hp s)

/-- The same characterization with the explicit minimum coefficient. -/
theorem polynomial_finiteMSE_unconditional_explicit_optimality_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) atTop
      (𝓝 ((p / 3) * (3 * principalLogarithmicDiagonalCoefficient p / (p - 1)) ^
        ((p - 1) / p))) ↔
    Tendsto (fun C : ℕ => (s C - principalCanonicalEquilibriumExponent p) *
      Real.log (C : ℝ)) atTop (𝓝 (principalLogarithmicEquilibrium p)) :=
  (polynomial_finiteMSE_tendsto_iff_principal p hp s _).trans
    (principal_unconditional_explicit_optimality_iff p hp s)

/-- Attainment is equivalent to agreement with the refined trajectory up to
an error vanishing at logarithmic scale. -/
theorem polynomial_finiteMSE_unconditional_refined_optimality_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) ↔
    Tendsto (fun C : ℕ => (s C - principalRefinedTrajectory p C) *
      Real.log (C : ℝ)) atTop (𝓝 0) :=
  (polynomial_finiteMSE_tendsto_iff_principal p hp s _).trans
    (principal_unconditional_refined_optimality_iff p hp s)

end
end NRRGProportionalCutoff
