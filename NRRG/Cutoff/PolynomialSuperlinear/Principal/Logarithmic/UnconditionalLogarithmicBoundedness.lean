import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.UnconditionalCanonicalLocalization

/-! # Unconditional Logarithmic Boundedness -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Bounded logarithmic displacement forces convergence without assuming a displacement limit. -/
theorem principal_tendsto_of_bounded_logarithmic_displacement
    (s : ℕ → ℝ) (a T : ℝ)
    (hT : ∀ᶠ C : ℕ in atTop,
      |(s C - a) * Real.log (C : ℝ)| ≤ T) :
    Tendsto s atTop (𝓝 a) := by
  have hl : Tendsto (fun C : ℕ => Real.log (C : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hlarge : ∀ᶠ C : ℕ in atTop,
      max 1 (T / ε + 1) ≤ Real.log (C : ℝ) :=
    (tendsto_atTop.1 hl) _
  filter_upwards [hT, hlarge] with C hC hlog
  have hp : 0 < Real.log (C : ℝ) := by
    have hh := (le_max_left (1 : ℝ) (T / ε + 1)).trans hlog
    linarith
  have hq : T / ε < Real.log (C : ℝ) := by
    have hh := (le_max_right (1 : ℝ) (T / ε + 1)).trans hlog
    linarith
  have hprod : T < ε * Real.log (C : ℝ) := by
    have hh := (div_lt_iff₀ hε).mp hq
    simpa only [mul_comm] using hh
  rw [abs_mul, abs_of_pos hp] at hC
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hC hprod) hp.le

/-- The explicit logarithmic localization bound holds for every eventually bounded moment
    trajectory. -/
theorem principal_unconditional_logarithmic_localization
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (M : ℝ) (hM : ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ M) :
    ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤
        Real.log (M / principalLogarithmicCoercivityConstant p) /
          principalLogarithmicCoercivityRate p :=
  principal_logarithmic_localization p hp s
    (principal_bounded_moment_tendsto_canonical p hp s M hM) M hM

/-- Global boundedness equivalence for arbitrary real exponent trajectories. -/
theorem principal_unconditional_logarithmic_boundedness_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    (∃ M : ℝ, ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ M) ↔
    (∃ T : ℝ, ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤ T) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨_, principal_unconditional_logarithmic_localization p hp s M hM⟩
  · rintro ⟨T, hT⟩
    have hs := principal_tendsto_of_bounded_logarithmic_displacement s
      (principalCanonicalEquilibriumExponent p) T hT
    exact (principal_logarithmic_boundedness_iff p hp s hs).2 ⟨T, hT⟩

end
end NRRGProportionalCutoff
