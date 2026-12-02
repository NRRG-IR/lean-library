import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.UnconditionalAsymptoticOptimality

/-! # Global Asymptotic Minimum -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Competitive trajectories cannot fall asymptotically below the profile minimum. -/
theorem polynomial_finiteMSE_bounded_eventual_lower
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M e : ℝ) (he : 0 < e)
    (hM : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) :
    ∀ᶠ C : ℕ in atTop,
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) - e ≤
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) := by
  let L := principalLogarithmicProfile p (principalLogarithmicEquilibrium p)
  let P := fun C : ℕ => principalLogarithmicProfile p
    ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
  let F := polynomialBenchmarkNRRGSecondMoment p s
  let R := fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
    finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)
  have hL : 0 < L := principal_logarithmic_profile_pos p _ hp
  let d := min (1 / 2 : ℝ) (e / (2 * L))
  have hd : 0 < d := lt_min (by norm_num) (div_pos he (by positivity))
  have hd1 : d ≤ 1 / 2 := min_le_left _ _
  have hd2 : d ≤ e / (2 * L) := min_le_right _ _
  have hdL := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp hd2
  have hs := polynomial_finiteMSE_bounded_tendsto_canonical p hp s M hM
  have hr : Tendsto (fun C => F C / P C) atTop (𝓝 1) :=
    principal_logarithmic_relative_profile_asymptotic p hp s hs
  have ha : Tendsto (fun C => R C - F C) atTop (𝓝 0) :=
    polynomial_finiteMSE_sub_principal_tendsto_zero_of_risk_bounded p hp s M hM
  change ∀ᶠ C : ℕ in atTop, L - e ≤ R C
  filter_upwards [Metric.tendsto_nhds.1 hr d hd,
    Metric.tendsto_nhds.1 ha (e / 2) (by linarith)] with C hC hA
  rw [Real.dist_eq] at hC hA
  have hP : L ≤ P C := principal_logarithmic_equilibrium_min p _ hp
  have hPpos : 0 < P C := lt_of_lt_of_le hL hP
  have hratio : 1 - d ≤ F C / P C := by
    have hh := (abs_lt.mp hC).1
    linarith
  have hF := (le_div_iff₀ hPpos).mp hratio
  have hm := mul_le_mul_of_nonneg_left hP (show 0 ≤ 1 - d by linarith)
  have hA' := (abs_lt.mp hA).1
  nlinarith only [hF, hm, hdL, hA']

/-- The lower bound is uniform over all real exponents, not just convergent trajectories. -/
theorem polynomial_finiteMSE_uniform_eventual_lower
    (p : ℝ) (hp : 1 < p) (e : ℝ) (he : 0 < e) :
    ∀ᶠ C : ℕ in atTop, ∀ x : ℝ,
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) - e ≤
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x := by
  classical
  let L := principalLogarithmicProfile p (principalLogarithmicEquilibrium p)
  let R := fun (C : ℕ) (x : ℝ) => (C : ℝ) ^ (p - 1 / p) *
    finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x
  let s : ℕ → ℝ := fun C => if h : ∃ x : ℝ, R C x < L - e then
    Classical.choose h else principalRefinedTrajectory p C
  have href : Tendsto (fun C => R C (principalRefinedTrajectory p C)) atTop (𝓝 L) := by
    dsimp only [R, L]
    rw [principal_logarithmic_equilibrium_minimum_coefficient p hp]
    exact polynomial_finiteMSE_refined_trajectory_explicit_limit p hp
  have hb : ∀ᶠ C : ℕ in atTop, R C (s C) ≤ L + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 href 1 (by norm_num)] with C hC
    rw [Real.dist_eq] at hC
    by_cases h : ∃ x : ℝ, R C x < L - e
    · have hh := Classical.choose_spec h
      dsimp only [s]
      rw [dite_eq_left h]
      linarith
    · dsimp only [s]
      rw [dite_eq_right h]
      have hh := (abs_lt.mp hC).2
      linarith
  have hlo : ∀ᶠ C : ℕ in atTop, L - e ≤ R C (s C) :=
    polynomial_finiteMSE_bounded_eventual_lower p hp s (L + 1) e he hb
  change ∀ᶠ C : ℕ in atTop, ∀ x : ℝ, L - e ≤ R C x
  filter_upwards [hlo] with C hC x
  by_contra hn
  have h : ∃ y : ℝ, R C y < L - e := ⟨x, lt_of_not_ge hn⟩
  have hh := Classical.choose_spec h
  dsimp only [s] at hC
  rw [dite_eq_left h] at hC
  exact (not_lt_of_ge hC) hh

/-- Every real exponent trajectory satisfies the global asymptotic lower bound. -/
theorem polynomial_finiteMSE_global_eventual_lower
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (e : ℝ) (he : 0 < e) :
    ∀ᶠ C : ℕ in atTop,
      principalLogarithmicProfile p (principalLogarithmicEquilibrium p) - e ≤
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) := by
  filter_upwards [polynomial_finiteMSE_uniform_eventual_lower p hp e he] with C hC
  exact hC (s C)

end
end NRRGProportionalCutoff
