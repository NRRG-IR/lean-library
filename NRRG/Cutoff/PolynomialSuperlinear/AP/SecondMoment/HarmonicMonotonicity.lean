import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicGrowth

/-!
# Monotonicity of the cutoff harmonic sum

Exact finite monotonicity consequences of the successor recurrence. These
results do not assume a logarithmic estimate or an asymptotic theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Every successor increment of the cutoff harmonic sum is positive. -/
theorem apCutoffHarmonic_lt_succ (K : ℕ) :
    apCutoffHarmonic K < apCutoffHarmonic (K + 1) := by
  rw [apCutoffHarmonic_succ]
  have h : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  linarith

/-- The cutoff harmonic sum is monotone in the natural-number cutoff. -/
theorem apCutoffHarmonic_mono {K L : ℕ} (hKL : K ≤ L) :
    apCutoffHarmonic K ≤ apCutoffHarmonic L := by
  induction L, hKL using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih =>
      exact le_trans ih (le_of_lt (apCutoffHarmonic_lt_succ n))

/-- The cutoff harmonic sum is strictly increasing in the cutoff. -/
theorem apCutoffHarmonic_strictMono : StrictMono apCutoffHarmonic := by
  intro K L hKL
  have hsucc : K + 1 ≤ L := Nat.succ_le_iff.mpr hKL
  exact lt_of_lt_of_le (apCutoffHarmonic_lt_succ K)
    (apCutoffHarmonic_mono hsucc)

/-- Every nonempty cutoff has harmonic mass at least one. -/
theorem apCutoffHarmonic_one_le {K : ℕ} (hK : 1 ≤ K) :
    1 ≤ apCutoffHarmonic K := by
  have h := apCutoffHarmonic_mono hK
  have hone : apCutoffHarmonic 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 by omega, apCutoffHarmonic_succ,
      apCutoffHarmonic_zero]
    norm_num
  rw [hone] at h
  exact h

end
end NRRGProportionalCutoff
