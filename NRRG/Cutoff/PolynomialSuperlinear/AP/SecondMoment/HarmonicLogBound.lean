import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicLogBridge

/-!
# Unconditional logarithmic upper bound for cutoff harmonic sums

The increment estimate follows from `Real.add_one_le_exp` applied to
`log n - log (n+1)`.  The previously established finite induction bridge
then yields the bound for every positive natural cutoff.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The logarithmic increment dominates the next reciprocal term. -/
theorem apCutoffHarmonic_log_increment (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hn0 : 0 < n := by omega
    exact_mod_cast hn0
  have hnext : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hexp := Real.add_one_le_exp
    (Real.log (n : ℝ) - Real.log ((n : ℝ) + 1))
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  rw [Real.exp_sub, Real.exp_log hnpos, Real.exp_log hnext] at hexp
  have hratio : (n : ℝ) / ((n : ℝ) + 1) =
      1 - 1 / ((n : ℝ) + 1) := by
    field_simp
    ring
  rw [hratio] at hexp
  linarith

/-- Unconditional logarithmic bound on the cutoff harmonic sum. -/
theorem apCutoffHarmonic_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    apCutoffHarmonic K ≤ 1 + Real.log (K : ℝ) := by
  exact apCutoffHarmonic_le_one_add_log_of_increment
    apCutoffHarmonic_log_increment K hK

end
end NRRGProportionalCutoff
