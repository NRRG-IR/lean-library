import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.AsymptoticUniqueness
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.CenteredStability

/-! # Variational Stability -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Absolute profile approximation along every competitive trajectory. -/
theorem polynomial_finiteMSE_sub_profile_tendsto_zero_of_bounded
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M : ℝ)
    (hM : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) -
      principalLogarithmicProfile p
        ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)))
      atTop (𝓝 0) := by
  let F := polynomialBenchmarkNRRGSecondMoment p s
  let P := fun C : ℕ => principalLogarithmicProfile p
    ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
  let R := fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
    finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)
  let B := max (1 : ℝ) (2 * M + 2)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs := polynomial_finiteMSE_bounded_tendsto_canonical p hp s M hM
  have hr : Tendsto (fun C => F C / P C) atTop (𝓝 1) :=
    principal_logarithmic_relative_profile_asymptotic p hp s hs
  have hf := polynomial_principal_bounded_of_finiteMSE_bounded p hp s M hM
  have ha : Tendsto (fun C => R C - F C) atTop (𝓝 0) :=
    polynomial_finiteMSE_sub_principal_tendsto_zero_of_risk_bounded p hp s M hM
  have hP : ∀ᶠ C : ℕ in atTop, P C ≤ 2 * B := by
    filter_upwards [Metric.tendsto_nhds.1 hr (1 / 2) (by norm_num), hf] with C hc hb
    rw [Real.dist_eq] at hc
    have hpC : 0 < P C := principal_logarithmic_profile_pos p _ hp
    have hh : 1 / 2 ≤ F C / P C := by
      have hh' := (abs_lt.mp hc).1
      linarith
    have hm := (le_div_iff₀ hpC).mp hh
    change F C ≤ 2 * M + 2 at hb
    have hb' : F C ≤ B := le_trans hb (le_max_right _ _)
    linarith
  have hratio : Tendsto (fun C => F C / P C - 1) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hr.sub hconst
    simpa only [sub_self] using h
  have hFP : Tendsto (fun C => F C - P C) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e he
    have hd : 0 < e / (2 * B) := div_pos he (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hratio _ hd, hP] with C hc hb
    rw [Real.dist_eq, sub_zero] at hc ⊢
    have hpC : 0 < P C := principal_logarithmic_profile_pos p _ hp
    have heq : F C - P C = (F C / P C - 1) * P C := by
      field_simp [ne_of_gt hpC]
    rw [heq, abs_mul, abs_of_pos hpC]
    calc
      |F C / P C - 1| * P C ≤ |F C / P C - 1| * (2 * B) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ < e := (lt_div_iff₀ (show 0 < 2 * B by positivity)).mp hc
  have h := ha.add hFP
  rw [add_zero] at h
  change Tendsto (fun C => R C - F C + (F C - P C)) atTop (𝓝 0) at h
  have heq : (fun C => R C - F C + (F C - P C)) = (fun C => R C - P C) := by
    funext C
    ring
  rw [heq] at h
  exact h

/-- Quadratic stability of the original normalized excess risk, up to a vanishing error. -/
theorem polynomial_normalized_excess_risk_quadratic_stability
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M e : ℝ) (he : 0 < e)
    (hM : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) :
    ∀ᶠ C : ℕ in atTop,
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) *
        principalLogarithmicStabilityConstant p *
        ((s C - principalRefinedTrajectory p C) * Real.log (C : ℝ)) ^ 2 ≤
      polynomialNormalizedExcessRisk p s C + e := by
  let L := principalLogarithmicProfile p (principalLogarithmicEquilibrium p)
  let P := fun C : ℕ => principalLogarithmicProfile p
    ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
  let R := fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
    finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)
  have hL : 0 < L := principal_logarithmic_profile_pos p _ hp
  have ha : Tendsto (fun C => R C - P C) atTop (𝓝 0) :=
    polynomial_finiteMSE_sub_profile_tendsto_zero_of_bounded p hp s M hM
  have hj : Tendsto (polynomialNormalizedRiskInfimum p) atTop (𝓝 L) :=
    polynomial_normalized_risk_infimum_tendsto p hp
  filter_upwards [Metric.tendsto_nhds.1 ha (e / 2) (by linarith),
    Metric.tendsto_nhds.1 hj (e / 2) (by linarith),
    eventually_ge_atTop (2 : ℕ)] with C hc hJ hC
  rw [Real.dist_eq, sub_zero] at hc
  rw [Real.dist_eq] at hJ
  let u := (s C - principalRefinedTrajectory p C) * Real.log (C : ℝ)
  have hd := principal_logarithmic_trajectory_displacement p
    (principalLogarithmicEquilibrium p) C hC
  change (principalRefinedTrajectory p C - principalCanonicalEquilibriumExponent p) *
    Real.log (C : ℝ) = principalLogarithmicEquilibrium p at hd
  have heq : principalLogarithmicEquilibrium p + u =
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ) := by
    dsimp only [u]
    rw [← hd]
    ring
  have hst := principal_logarithmic_centered_stability p u hp
  rw [heq] at hst
  change 1 + principalLogarithmicStabilityConstant p * u ^ 2 ≤ P C / L at hst
  have hm := (le_div_iff₀ hL).mp hst
  have hc' := (abs_lt.mp hc).1
  have hj' := (abs_lt.mp hJ).2
  change L * principalLogarithmicStabilityConstant p * u ^ 2 ≤
    R C - polynomialNormalizedRiskInfimum p C + e
  nlinarith only [hm, hc', hj']

end
end NRRGProportionalCutoff
