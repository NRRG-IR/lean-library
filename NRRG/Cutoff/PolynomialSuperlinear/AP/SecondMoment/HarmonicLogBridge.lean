import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicConcavity

/-!
# Logarithmic harmonic bound: finite induction bridge

The algebraic induction is separated from the analytic logarithm-increment
inequality. This makes the precise remaining real-analysis obligation explicit.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- A general increment-majorization principle for the cutoff harmonic sum. -/
theorem apCutoffHarmonic_le_of_increment_bound
    (g : ℕ → ℝ)
    (hzero : 0 ≤ g 0)
    (hstep : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ g (n + 1) - g n) :
    ∀ K : ℕ, apCutoffHarmonic K ≤ g K := by
  intro K
  induction K with
  | zero =>
      rw [apCutoffHarmonic_zero]
      exact hzero
  | succ n ih =>
      rw [apCutoffHarmonic_succ]
      have hs := hstep n
      linarith

/-- The first harmonic term is exactly one. -/
theorem apCutoffHarmonic_one : apCutoffHarmonic 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by omega, apCutoffHarmonic_succ,
    apCutoffHarmonic_zero]
  norm_num

/-- The finite induction step for the sharp logarithmic envelope.
    The sole external obligation is the displayed logarithm-increment estimate. -/
theorem apCutoffHarmonic_le_one_add_log_of_increment
    (hlog : ∀ n : ℕ, 1 ≤ n →
      1 / ((n : ℝ) + 1) ≤
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :
    ∀ K : ℕ, 1 ≤ K →
      apCutoffHarmonic K ≤ 1 + Real.log (K : ℝ) := by
  intro K
  induction K with
  | zero =>
      intro hK
      omega
  | succ n ih =>
      intro _
      by_cases hn : n = 0
      · subst n
        rw [apCutoffHarmonic_one]
        norm_num
      · have hnpos : 1 ≤ n := by omega
        have hprev := ih hnpos
        rw [apCutoffHarmonic_succ]
        have hs := hlog n hnpos
        linarith

end
end NRRGProportionalCutoff
