import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicFiniteBounds

/-!
# Exact harmonic growth and monotonicity

Finite identities supporting subsequent logarithmic estimates. No asymptotic
claim is made here.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The cutoff harmonic sum at zero is zero. -/
theorem apCutoffHarmonic_zero : apCutoffHarmonic 0 = 0 := by
  simp [apCutoffHarmonic]

/-- Adding one rank increases the harmonic sum by its reciprocal rank. -/
theorem apCutoffHarmonic_succ (K : ℕ) :
    apCutoffHarmonic (K + 1) =
      apCutoffHarmonic K + 1 / ((K : ℝ) + 1) := by
  unfold apCutoffHarmonic
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => 1 / ((i : ℝ) + 1)) (K + 1)]
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => 1 / ((i : ℝ) + 1)) K]
  rw [Finset.sum_range_succ]

end
end NRRGProportionalCutoff
