import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.GlobalFixedExponentDichotomy

/-! # Fixed Exponent Relative Superiority -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The canonical limiting coefficient is strictly positive. -/
theorem principal_canonical_limit_pos (p : ℝ) (hp : 1 < p) :
    0 < principalCanonicalLimit p := by
  have hp0 : 0 < p := by linarith
  have hz := principal_concentration_realZeta_one_le (1 + 1 / p)
    (by linarith [one_div_pos.mpr hp0])
  have hn : 0 ≤ (p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p) :=
    mul_nonneg (by positivity) (by linarith)
  unfold principalCanonicalLimit
  linarith

/-- Every noncanonical fixed geometry has unbounded relative second moment. -/
theorem principal_noncanonical_to_canonical_ratio_divergence
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s)
    (hne : s ≠ principalCanonicalEquilibriumExponent p) :
    Tendsto (fun C : ℕ => polynomialBenchmarkNRRGSecondMoment p (fun _ => s) C /
      polynomialBenchmarkNRRGSecondMoment p
        (fun _ => principalCanonicalEquilibriumExponent p) C) atTop atTop := by
  let f := polynomialBenchmarkNRRGSecondMoment p (fun _ => s)
  let g := polynomialBenchmarkNRRGSecondMoment p
    (fun _ => principalCanonicalEquilibriumExponent p)
  have hf : Tendsto f atTop atTop :=
    principal_noncanonical_fixed_moment_divergence p s hp hs0 hne
  have hg : Tendsto g atTop (𝓝 (principalCanonicalLimit p)) :=
    principal_canonical_equilibrium_asymptotic p hp
  have hL := principal_canonical_limit_pos p hp
  have hi : Tendsto (fun C : ℕ => 1 / g C) atTop
      (𝓝 (1 / principalCanonicalLimit p)) := by
    simpa only [Pi.div_def] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).div hg (ne_of_gt hL))
  have hm := principal_positive_limit_mul_divergent
    (fun C : ℕ => 1 / g C) f (1 / principalCanonicalLimit p)
    (one_div_pos.mpr hL) hi hf
  simpa only [f, g, div_eq_mul_inv, one_mul] using hm

/-- The canonical geometry has vanishing relative second moment. -/
theorem principal_canonical_to_noncanonical_ratio_zero
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s)
    (hne : s ≠ principalCanonicalEquilibriumExponent p) :
    Tendsto (fun C : ℕ => polynomialBenchmarkNRRGSecondMoment p
      (fun _ => principalCanonicalEquilibriumExponent p) C /
      polynomialBenchmarkNRRGSecondMoment p (fun _ => s) C) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (principal_noncanonical_to_canonical_ratio_divergence p s hp hs0 hne)
  simpa only [Function.comp_def, inv_div] using h

/-- The canonical geometry eventually has strictly smaller second moment. -/
theorem principal_canonical_eventually_strictly_superior
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s)
    (hne : s ≠ principalCanonicalEquilibriumExponent p) :
    ∀ᶠ C : ℕ in atTop,
      polynomialBenchmarkNRRGSecondMoment p
        (fun _ => principalCanonicalEquilibriumExponent p) C <
      polynomialBenchmarkNRRGSecondMoment p (fun _ => s) C := by
  have hg : Tendsto (polynomialBenchmarkNRRGSecondMoment p
      (fun _ => principalCanonicalEquilibriumExponent p)) atTop
      (𝓝 (principalCanonicalLimit p)) :=
    principal_canonical_equilibrium_asymptotic p hp
  have hf := principal_noncanonical_fixed_moment_divergence p s hp hs0 hne
  have hu := hg.eventually (gt_mem_nhds
    (show principalCanonicalLimit p < principalCanonicalLimit p + 1 by linarith))
  have hl := (tendsto_atTop.1 hf) (principalCanonicalLimit p + 1)
  filter_upwards [hu, hl] with C hC hD
  exact lt_of_lt_of_le hC hD

end
end NRRGProportionalCutoff
