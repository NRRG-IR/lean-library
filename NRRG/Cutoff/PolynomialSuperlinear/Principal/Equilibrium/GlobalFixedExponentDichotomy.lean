import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.SupercriticalDivergence

/-! # Global Fixed Exponent Dichotomy -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The exact finite coefficient at the canonical fixed exponent. -/
def principalCanonicalLimit (p : ℝ) : ℝ :=
  1 / 3 + (p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p)

/-- Every noncanonical nonnegative fixed exponent diverges. -/
theorem principal_noncanonical_fixed_moment_divergence
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s)
    (hne : s ≠ principalCanonicalEquilibriumExponent p) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => s)) atTop atTop := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact principal_subcanonical_moment_divergence p s hp hs0 hlt
  · rcases lt_trichotomy s 1 with hlt | heq | hgt1
    · exact principal_supercanonical_intermediate_moment_divergence p s hp hgt hlt
    · subst s
      exact principal_second_critical_moment_divergence p hp
    · exact principal_supercritical_moment_divergence p s hp hgt1

/-- A real sequence cannot have both a finite limit and positive divergence. -/
theorem principal_finite_limit_not_divergent (f : ℕ → ℝ) (L : ℝ)
    (hf : Tendsto f atTop (𝓝 L)) : ¬ Tendsto f atTop atTop := by
  intro hg
  have hupper : ∀ᶠ C in atTop, f C < L + 1 :=
    hf.eventually (gt_mem_nhds (by linarith : L < L + 1))
  have hlower : ∀ᶠ C in atTop, L + 1 ≤ f C :=
    (tendsto_atTop.1 hg) (L + 1)
  have hfalse : ∀ᶠ C : ℕ in atTop, False := by
    filter_upwards [hupper, hlower] with C hu hl
    exact (not_lt_of_ge hl) hu
  obtain ⟨C, hC⟩ := hfalse.exists
  exact hC

/-- Exact identification of every possible finite limit. -/
theorem principal_fixed_moment_finite_limit_iff
    (p s L : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => s)) atTop (𝓝 L) ↔
      s = principalCanonicalEquilibriumExponent p ∧ L = principalCanonicalLimit p := by
  constructor
  · intro hf
    have hs : s = principalCanonicalEquilibriumExponent p := by
      by_contra hne
      exact principal_finite_limit_not_divergent _ L hf
        (principal_noncanonical_fixed_moment_divergence p s hp hs0 hne)
    subst s
    refine ⟨rfl, ?_⟩
    exact tendsto_nhds_unique hf (principal_canonical_equilibrium_asymptotic p hp)
  · rintro ⟨rfl, rfl⟩
    exact principal_canonical_equilibrium_asymptotic p hp

/-- Existence of a finite limit characterizes the canonical exponent. -/
theorem principal_fixed_moment_has_finite_limit_iff
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s) :
    (∃ L : ℝ, Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => s))
      atTop (𝓝 L)) ↔ s = principalCanonicalEquilibriumExponent p := by
  constructor
  · rintro ⟨L, hL⟩
    exact ((principal_fixed_moment_finite_limit_iff p s L hp hs0).1 hL).1
  · intro hs
    exact ⟨principalCanonicalLimit p,
      (principal_fixed_moment_finite_limit_iff p s _ hp hs0).2 ⟨hs, rfl⟩⟩

/-- Positive divergence characterizes every noncanonical fixed exponent. -/
theorem principal_fixed_moment_divergence_iff
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => s)) atTop atTop ↔
      s ≠ principalCanonicalEquilibriumExponent p := by
  constructor
  · intro hd hs
    subst s
    exact principal_finite_limit_not_divergent _ (principalCanonicalLimit p)
      (principal_canonical_equilibrium_asymptotic p hp) hd
  · exact principal_noncanonical_fixed_moment_divergence p s hp hs0

end
end NRRGProportionalCutoff
