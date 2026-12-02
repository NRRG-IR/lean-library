import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.GlobalInfimumConvergence

/-! # Asymptotic Minimizing Sequences -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Excess of the normalized original risk above its global infimum. -/
def polynomialNormalizedExcessRisk (p : ℝ) (s : ℕ → ℝ) (C : ℕ) : ℝ :=
  (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) -
    polynomialNormalizedRiskInfimum p C

/-- Excess risk is nonnegative at every capacity. -/
theorem polynomial_normalized_excess_risk_nonneg
    (p : ℝ) (s : ℕ → ℝ) (C : ℕ) :
    0 ≤ polynomialNormalizedExcessRisk p s C := by
  unfold polynomialNormalizedExcessRisk
  exact sub_nonneg.mpr (polynomial_normalized_risk_infimum_le p C (s C))

/-- Vanishing excess is equivalent to attainment of the limiting optimal value. -/
theorem polynomial_normalized_excess_risk_tendsto_zero_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (polynomialNormalizedExcessRisk p s) atTop (𝓝 0) ↔
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) := by
  have hJ := polynomial_normalized_risk_infimum_tendsto p hp
  constructor
  · intro hE
    have h := hE.add hJ
    rw [zero_add] at h
    have heq : (fun C : ℕ => polynomialNormalizedExcessRisk p s C +
        polynomialNormalizedRiskInfimum p C) =
        (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
          finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) := by
      funext C
      unfold polynomialNormalizedExcessRisk
      ring
    change Tendsto (fun C : ℕ => polynomialNormalizedExcessRisk p s C +
      polynomialNormalizedRiskInfimum p C) atTop _ at h
    rw [heq] at h
    exact h
  · intro hR
    have h := hR.sub hJ
    rw [sub_self] at h
    exact h

/-- Global asymptotic minimization is equivalent to logarithmic equilibrium. -/
theorem polynomial_normalized_excess_risk_logarithmic_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (polynomialNormalizedExcessRisk p s) atTop (𝓝 0) ↔
    Tendsto (fun C : ℕ => (s C - principalCanonicalEquilibriumExponent p) *
      Real.log (C : ℝ)) atTop (𝓝 (principalLogarithmicEquilibrium p)) :=
  (polynomial_normalized_excess_risk_tendsto_zero_iff p hp s).trans
    (polynomial_finiteMSE_unconditional_asymptotic_optimality_iff p hp s)

/-- Global asymptotic minimization is equivalent to refined trajectory agreement. -/
theorem polynomial_normalized_excess_risk_refined_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Tendsto (polynomialNormalizedExcessRisk p s) atTop (𝓝 0) ↔
    Tendsto (fun C : ℕ => (s C - principalRefinedTrajectory p C) *
      Real.log (C : ℝ)) atTop (𝓝 0) :=
  (polynomial_normalized_excess_risk_tendsto_zero_iff p hp s).trans
    (polynomial_finiteMSE_unconditional_refined_optimality_iff p hp s)

/-- The refined equilibrium trajectory is globally asymptotically minimizing. -/
theorem polynomial_refined_trajectory_excess_risk_tendsto_zero
    (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialNormalizedExcessRisk p (principalRefinedTrajectory p))
      atTop (𝓝 0) := by
  apply (polynomial_normalized_excess_risk_refined_iff p hp _).2
  simpa only [sub_self, zero_mul] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- Any eventually exact global minimizing trajectory has the refined asymptotics. -/
theorem polynomial_exact_minimizing_trajectory_refined
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) =
        polynomialNormalizedRiskInfimum p C) :
    Tendsto (fun C : ℕ => (s C - principalRefinedTrajectory p C) *
      Real.log (C : ℝ)) atTop (𝓝 0) := by
  apply (polynomial_normalized_excess_risk_refined_iff p hp s).1
  apply Metric.tendsto_nhds.2
  intro e he
  filter_upwards [hs] with C hC
  rw [polynomialNormalizedExcessRisk, hC, sub_self]
  simpa only [dist_self] using he

end
end NRRGProportionalCutoff
