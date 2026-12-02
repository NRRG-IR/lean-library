import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.UniformSupercanonicalDivergence

/-! # Unconditional Canonical Localization -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Bounded normalized moments force canonical convergence for arbitrary real trajectories. -/
theorem principal_bounded_moment_tendsto_canonical
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (M : ℝ) (hM : ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p s C ≤ M) :
    Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)) := by
  let q := principalCanonicalEquilibriumExponent p
  have hq0 : 0 < q := by
    have h := (principal_canonical_equilibrium_range p hp).1
    change 1 / 2 < q at h
    linarith
  have hq1 : q < 1 := (principal_canonical_equilibrium_range p hp).2
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := min (ε / 2) (min (q / 2) ((1 - q) / 2))
  have hd : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hde : δ ≤ ε / 2 := min_le_left _ _
  have hdq : δ ≤ q / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : δ ≤ (1 - q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha0 : 0 ≤ q - δ := by linarith
  have ha : q - δ < principalCanonicalEquilibriumExponent p := by
    change q - δ < q
    linarith
  have hb : principalCanonicalEquilibriumExponent p < q + δ := by
    change q < q + δ
    linarith
  have hb1 : q + δ < 1 := by linarith
  have hlo := principal_bounded_moment_eventually_above_subcanonical
    p (q - δ) hp ha0 ha s M hM
  have hhi := principal_bounded_moment_eventually_below_supercanonical
    p (q + δ) hp hb hb1 s M hM
  filter_upwards [hlo, hhi] with C hClo hChi
  rw [Real.dist_eq]
  change |s C - q| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Any finite limiting normalized moment forces canonical convergence. -/
theorem principal_finite_moment_tendsto_canonical
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (L : ℝ)
    (hF : Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop (𝓝 L)) :
    Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)) := by
  apply principal_bounded_moment_tendsto_canonical p hp s (L + 1)
  filter_upwards [Metric.tendsto_nhds.1 hF 1 (by norm_num)] with C hC
  rw [Real.dist_eq] at hC
  have hh := (abs_lt.mp hC).2
  linarith

end
end NRRGProportionalCutoff
