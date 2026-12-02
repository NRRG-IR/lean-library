import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.ComponentLimitTransfer

/-!
# Exact criterion for vanishing of the normalized principal moment

The nonnegative diagonal/off-diagonal decomposition gives a two-sided
asymptotic criterion: the full normalized moment vanishes precisely when
both nonnegative components vanish. This holds for any real-valued exponent
sequence, including moving critical exponents.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Vanishing of the total normalized moment forces vanishing of its
nonnegative diagonal contribution. -/
theorem polynomialPrincipal_diagonal_tendsto_zero_of_moment
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hN : Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (polynomialPrincipalDiagonal p s)
      Filter.atTop (nhds 0) := by
  apply Filter.Tendsto.squeeze' tendsto_const_nhds hN
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    exact polynomialPrincipalDiagonal_nonneg p s C hC hp
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    exact (polynomialPrincipal_components_le_moment p hp s C hC).1

/-- Vanishing of the total normalized moment forces vanishing of its
nonnegative off-diagonal contribution. -/
theorem polynomialPrincipal_offDiagonal_tendsto_zero_of_moment
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hN : Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (polynomialPrincipalOffDiagonal p s)
      Filter.atTop (nhds 0) := by
  apply Filter.Tendsto.squeeze' tendsto_const_nhds hN
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    exact polynomialPrincipalOffDiagonal_nonneg p s C hC hp
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
    exact (polynomialPrincipal_components_le_moment p hp s C hC).2

/-- The full normalized principal moment vanishes if and only if both
nonnegative components vanish. No cancellation is possible. -/
theorem polynomialPrincipal_moment_tendsto_zero_iff_components
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
        Filter.atTop (nhds 0) ↔
      Filter.Tendsto (polynomialPrincipalDiagonal p s)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (polynomialPrincipalOffDiagonal p s)
        Filter.atTop (nhds 0) := by
  constructor
  · intro hN
    exact ⟨polynomialPrincipal_diagonal_tendsto_zero_of_moment p hp s hN,
      polynomialPrincipal_offDiagonal_tendsto_zero_of_moment p hp s hN⟩
  · rintro ⟨hd, ho⟩
    exact polynomialPrincipal_moment_tendsto_of_diagonal_zero p hp s 0 hd ho

end
end NRRGProportionalCutoff
