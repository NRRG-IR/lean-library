import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.IteratedDyadicBounds

/-!
# Global power-scale bounds for harmonic sums

For every positive cutoff `K` and nonnegative exponent `s`,
`K * K^(-s) ≤ H_K(s) ≤ K`.
This is a global polynomial lower bound (not merely a dyadic estimate).
It identifies the correct power scale for the lower bound, although the
sharp asymptotic coefficient `1/(1-s)` requires integral comparison.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Every rank among the first `K` has weight at least the final rank's weight. -/
theorem principal_harmonic_global_power_lower (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (K : ℝ) * ((K : ℝ) ^ (-s)) ≤ harmonic K s := by
  have h := (principal_harmonic_tail_endpoint_bounds 0 K hs).1
  have hzero : harmonic 0 s = 0 := by
    unfold harmonic
    simp
  simpa only [Nat.zero_add, Nat.cast_zero, hzero, sub_zero] using h

/-- Global polynomial lower and linear upper bounds, simultaneously. -/
theorem principal_harmonic_global_power_sandwich (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (K : ℝ) * ((K : ℝ) ^ (-s)) ≤ harmonic K s ∧
      harmonic K s ≤ (K : ℝ) := by
  exact ⟨principal_harmonic_global_power_lower K hs,
    principal_harmonic_le_cutoff K hs⟩

/-- The global polynomial lower bound is strictly positive at positive cutoffs. -/
theorem principal_harmonic_global_power_positive (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hK : 0 < K) :
    0 < harmonic K s := by
  have hcast : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpow : 0 < (K : ℝ) ^ (-s) := Real.rpow_pos_of_pos hcast _
  have hprod : 0 < (K : ℝ) * ((K : ℝ) ^ (-s)) := mul_pos hcast hpow
  exact lt_of_lt_of_le hprod (principal_harmonic_global_power_lower K hs)

end
end NRRGProportionalCutoff
