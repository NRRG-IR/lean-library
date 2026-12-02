import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.IncrementBounds

/-!
# Exact harmonic tail identity

The harmonic increment between arbitrary finite cutoffs is exactly the
sum of the added reciprocal-rank weights. This identifies the discrete
tail that will be compared with the corresponding integral in the
power-sum asymptotic proof.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- An exact formula for the harmonic mass added by `n` ranks. -/
theorem principal_harmonic_add_tail (K n : ℕ) (s : ℝ) :
    harmonic (K + n) s =
      harmonic K s +
        ∑ j ∈ Finset.range n, (((K + j + 1 : ℕ) : ℝ) ^ (-s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ, principal_harmonic_succ, ih, Finset.sum_range_succ]
      have hindex : K + n + 1 = K + (n + 1) := by omega
      simp only [hindex]
      ring

/-- Exact harmonic increment between two ordered cutoffs. -/
theorem principal_harmonic_interval_tail {K L : ℕ} (s : ℝ)
    (hKL : K ≤ L) :
    harmonic L s - harmonic K s =
      ∑ j ∈ Finset.range (L - K),
        (((K + j + 1 : ℕ) : ℝ) ^ (-s)) := by
  have h := principal_harmonic_add_tail K (L - K) s
  rw [Nat.add_sub_of_le hKL] at h
  linarith

/-- Every finite harmonic tail is nonnegative for arbitrary real exponents. -/
theorem principal_harmonic_interval_tail_nonneg {K L : ℕ} (s : ℝ)
    (_hKL : K ≤ L) :
    0 ≤ ∑ j ∈ Finset.range (L - K),
      (((K + j + 1 : ℕ) : ℝ) ^ (-s)) := by
  apply Finset.sum_nonneg
  intro j hj
  exact Real.rpow_nonneg (by positivity) _

end
end NRRGProportionalCutoff
