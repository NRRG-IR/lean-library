import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.GlobalAsymptoticMinimum

/-! # Global Infimum Convergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Infimum of the normalized original risk over all real exponents. -/
def polynomialNormalizedRiskInfimum (p : ℝ) (C : ℕ) : ℝ :=
  sInf (Set.range (fun x : ℝ => (C : ℝ) ^ (p - 1 / p) *
    finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x))

/-- The original squared-error objective is nonnegative, even at degenerate cutoffs. -/
theorem polynomial_finiteMSE_nonnegative (C K : ℕ) (x : ℝ) :
    0 ≤ finiteMSE C K x := by
  unfold finiteMSE
  positivity

/-- The normalized risk range is bounded below by zero. -/
theorem polynomial_normalized_risk_range_bddBelow (p : ℝ) (C : ℕ) :
    BddBelow (Set.range (fun x : ℝ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x)) := by
  refine ⟨0, ?_⟩
  rintro y ⟨x, rfl⟩
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg C) _)
    (polynomial_finiteMSE_nonnegative C _ x)

/-- The global infimum is no larger than the risk at any exponent. -/
theorem polynomial_normalized_risk_infimum_le (p : ℝ) (C : ℕ) (x : ℝ) :
    polynomialNormalizedRiskInfimum p C ≤
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x := by
  unfold polynomialNormalizedRiskInfimum
  exact csInf_le (polynomial_normalized_risk_range_bddBelow p C) ⟨x, rfl⟩

/-- The uniform global lower bound passes to the infimum. -/
theorem polynomial_normalized_risk_infimum_eventual_lower
    (p : ℝ) (hp : 1 < p) (e : ℝ) (he : 0 < e) :
    ∀ᶠ C : ℕ in atTop,
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) - e ≤
        polynomialNormalizedRiskInfimum p C := by
  filter_upwards [polynomial_finiteMSE_uniform_eventual_lower p hp e he] with C hC
  unfold polynomialNormalizedRiskInfimum
  apply le_csInf
  · exact ⟨_, ⟨(0 : ℝ), rfl⟩⟩
  · rintro y ⟨x, rfl⟩
    exact hC x

/-- Global optimal values converge to the minimum logarithmic coefficient. -/
theorem polynomial_normalized_risk_infimum_tendsto
    (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialNormalizedRiskInfimum p) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) := by
  let L := principalLogarithmicProfile p (principalLogarithmicEquilibrium p)
  have href : Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (principalRefinedTrajectory p C))
      atTop (𝓝 L) := by
    dsimp only [L]
    rw [principal_logarithmic_equilibrium_minimum_coefficient p hp]
    exact polynomial_finiteMSE_refined_trajectory_explicit_limit p hp
  change Tendsto (polynomialNormalizedRiskInfimum p) atTop (𝓝 L)
  apply Metric.tendsto_nhds.2
  intro e he
  filter_upwards [polynomial_normalized_risk_infimum_eventual_lower p hp (e / 2) (by linarith),
    Metric.tendsto_nhds.1 href e he] with C hlo hup
  rw [Real.dist_eq] at hup ⊢
  have hle := polynomial_normalized_risk_infimum_le p C (principalRefinedTrajectory p C)
  change L - e / 2 ≤ polynomialNormalizedRiskInfimum p C at hlo
  have hh := (abs_lt.mp hup).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Explicit closed-form limit of the normalized global infimum. -/
theorem polynomial_normalized_risk_infimum_explicit_tendsto
    (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialNormalizedRiskInfimum p) atTop
      (𝓝 ((p / 3) * (3 * principalLogarithmicDiagonalCoefficient p / (p - 1)) ^
        ((p - 1) / p))) := by
  rw [← principal_logarithmic_equilibrium_minimum_coefficient p hp]
  exact polynomial_normalized_risk_infimum_tendsto p hp

end
end NRRGProportionalCutoff
