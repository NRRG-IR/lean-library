import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.DyadicBlockBounds

/-!
# Harmonic dyadic doubling bound

For nonnegative reciprocal-rank exponents, doubling the number of ranks
increases the harmonic mass by at most a factor of two. The proof uses
previously formalized endpoint bounds rather than an integral estimate.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The mass of the first `K` ranks dominates `K` copies of the weight
at rank `K+1`. -/
theorem principal_harmonic_first_block_lower (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (K : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-s)) ≤ harmonic K s := by
  by_cases hK : K = 0
  · subst K
    simp [harmonic]
  · have h := (principal_harmonic_tail_endpoint_bounds 0 K hs).1
    have hzero : harmonic 0 s = 0 := by
      unfold harmonic
      simp
    have hweight :
        (((K + 1 : ℕ) : ℝ) ^ (-s)) ≤ (((K : ℕ) : ℝ) ^ (-s)) := by
      apply principal_reciprocal_power_antitone
        (by exact_mod_cast (Nat.pos_of_ne_zero hK))
        (by exact_mod_cast (Nat.le_succ K)) hs
    have hKnonneg : (0 : ℝ) ≤ K := by positivity
    have hmul := mul_le_mul_of_nonneg_left hweight hKnonneg
    simp only [Nat.zero_add, hzero, sub_zero] at h
    exact le_trans hmul h

/-- Harmonic mass is dyadically doubling with constant two, uniformly
in all nonnegative exponents. -/
theorem principal_harmonic_dyadic_le_two_mul (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic (2 * K) s ≤ 2 * harmonic K s := by
  have hupper := principal_harmonic_dyadic_growth_upper K hs
  have hlower := principal_harmonic_first_block_lower K hs
  linarith

/-- A two-sided comparison of harmonic masses at consecutive dyadic scales. -/
theorem principal_harmonic_dyadic_sandwich (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic K s ≤ harmonic (2 * K) s ∧
      harmonic (2 * K) s ≤ 2 * harmonic K s := by
  constructor
  · exact (principal_harmonic_mono_cutoff s) (by omega : K ≤ 2 * K)
  · exact principal_harmonic_dyadic_le_two_mul K hs

end
end NRRGProportionalCutoff
