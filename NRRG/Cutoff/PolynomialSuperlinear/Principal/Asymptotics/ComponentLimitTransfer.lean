import NRRG.Cutoff.PolynomialSuperlinear.Principal.Core.PositiveDecomposition

/-!
# Transfer of component limits to the polynomial principal moment

The finite diagonal/off-diagonal identity yields an asymptotic transfer theorem.
In particular, once the diagonal term is negligible, the principal moment has
exactly the same limiting behavior as the off-diagonal term. The statements
apply to arbitrary cutoff-dependent exponent sequences.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Limits of the two principal contributions add to the limit of the total. -/
theorem polynomialPrincipal_moment_tendsto_of_components
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (d o : ℝ)
    (hd : Filter.Tendsto (polynomialPrincipalDiagonal p s)
      Filter.atTop (nhds d))
    (ho : Filter.Tendsto (polynomialPrincipalOffDiagonal p s)
      Filter.atTop (nhds o)) :
    Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
      Filter.atTop (nhds (d + o)) := by
  have hsum := hd.add ho
  exact hsum.congr' (by
    filter_upwards
      [polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal_eventually
        p hp s] with C hC
    exact hC.symm)

/-- If the diagonal term vanishes, convergence of the off-diagonal term
implies convergence of the full principal moment to the same limit. -/
theorem polynomialPrincipal_moment_tendsto_of_diagonal_zero
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (o : ℝ)
    (hd : Filter.Tendsto (polynomialPrincipalDiagonal p s)
      Filter.atTop (nhds 0))
    (ho : Filter.Tendsto (polynomialPrincipalOffDiagonal p s)
      Filter.atTop (nhds o)) :
    Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
      Filter.atTop (nhds o) := by
  simpa using polynomialPrincipal_moment_tendsto_of_components p hp s 0 o hd ho

/-- Conversely, when the diagonal term vanishes, the off-diagonal term
inherits any finite limit of the full principal moment. -/
theorem polynomialPrincipal_offDiagonal_tendsto_of_diagonal_zero
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (o : ℝ)
    (hd : Filter.Tendsto (polynomialPrincipalDiagonal p s)
      Filter.atTop (nhds 0))
    (hN : Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
      Filter.atTop (nhds o)) :
    Filter.Tendsto (polynomialPrincipalOffDiagonal p s)
      Filter.atTop (nhds o) := by
  have hdiff := hN.sub hd
  have heq : ∀ᶠ C : ℕ in Filter.atTop,
      polynomialBenchmarkNRRGSecondMoment p s C -
          polynomialPrincipalDiagonal p s C =
        polynomialPrincipalOffDiagonal p s C := by
    filter_upwards
      [polynomialBenchmarkNRRGSecondMoment_eq_diagonal_add_offDiagonal_eventually
        p hp s] with C hC
    rw [hC]
    ring
  have hlim : Filter.Tendsto
      (fun C => polynomialBenchmarkNRRGSecondMoment p s C -
        polynomialPrincipalDiagonal p s C)
      Filter.atTop (nhds (o - 0)) := hdiff
  simpa using hlim.congr' heq

/-- With negligible diagonal energy, convergence of the principal moment
is equivalent to convergence of its off-diagonal contribution. -/
theorem polynomialPrincipal_moment_iff_offDiagonal_tendsto
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (o : ℝ)
    (hd : Filter.Tendsto (polynomialPrincipalDiagonal p s)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (polynomialBenchmarkNRRGSecondMoment p s)
        Filter.atTop (nhds o) ↔
      Filter.Tendsto (polynomialPrincipalOffDiagonal p s)
        Filter.atTop (nhds o) := by
  constructor
  · exact polynomialPrincipal_offDiagonal_tendsto_of_diagonal_zero p hp s o hd
  · exact polynomialPrincipal_moment_tendsto_of_diagonal_zero p hp s o hd

end
end NRRGProportionalCutoff
