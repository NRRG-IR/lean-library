import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.TwoSidedEquivalence

/-! # Unconditional Logarithmic Boundedness -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Explicit logarithmic localization from an eventual upper bound on the original MSE. -/
theorem polynomial_finiteMSE_unconditional_logarithmic_localization
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M : ℝ)
    (hM : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) :
    ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤
        Real.log ((2 * M + 2) / principalLogarithmicCoercivityConstant p) /
          principalLogarithmicCoercivityRate p :=
  principal_unconditional_logarithmic_localization p hp s (2 * M + 2)
    (polynomial_principal_bounded_of_finiteMSE_bounded p hp s M hM)

/-- The original MSE has the canonical decay rate precisely on the bounded
logarithmic displacement class, without assumptions on the exponent trajectory. -/
theorem polynomial_finiteMSE_unconditional_logarithmic_boundedness_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    (∃ M : ℝ, ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) ↔
    (∃ T : ℝ, ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤ T) :=
  (polynomial_finiteMSE_bounded_iff_principal_bounded p hp s).trans
    (principal_unconditional_logarithmic_boundedness_iff p hp s)

/-- Bounded logarithmic displacement implies additive equivalence of the two objectives. -/
theorem polynomial_finiteMSE_sub_principal_tendsto_zero_of_logarithmic_bounded
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (T : ℝ)
    (hT : ∀ᶠ C : ℕ in atTop,
      |(s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)| ≤ T) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) -
      polynomialBenchmarkNRRGSecondMoment p s C) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (principal_unconditional_logarithmic_boundedness_iff p hp s).2 ⟨T, hT⟩
  exact polynomial_finiteMSE_sub_principal_tendsto_zero p hp s M hM

end
end NRRGProportionalCutoff
