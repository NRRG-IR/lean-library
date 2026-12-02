import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.GlobalPowerBounds

/-!
# Subadditivity of nonnegative-exponent harmonic sums

For every nonnegative exponent, harmonic mass is subadditive in its cutoff:
`harmonic (K + L) s ≤ harmonic K s + harmonic L s`.
This extends the dyadic doubling inequality to arbitrary additive blocks and
makes the monotonicity of shifted rank weights explicit.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Shifting a positive rank to the right cannot increase its reciprocal weight. -/
theorem principal_harmonic_shifted_weight_le (K j : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (((K + j + 1 : ℕ) : ℝ) ^ (-s)) ≤
      (((j + 1 : ℕ) : ℝ) ^ (-s)) := by
  apply principal_reciprocal_power_antitone (by positivity)
    (by exact_mod_cast (Nat.le_add_left (j + 1) K)) hs

/-- Harmonic mass is subadditive with respect to arbitrary natural cutoffs. -/
theorem principal_harmonic_subadditive (K L : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic (K + L) s ≤ harmonic K s + harmonic L s := by
  induction L with
  | zero =>
      simp only [Nat.add_zero]
      have hz : harmonic 0 s = 0 := by
        unfold harmonic
        simp
      rw [hz, add_zero]
  | succ L ih =>
      have hw := principal_harmonic_shifted_weight_le K L hs
      have hstep :
          harmonic (K + (L + 1)) s =
            harmonic (K + L) s +
              (((K + L + 1 : ℕ) : ℝ) ^ (-s)) := by
        simpa only [Nat.add_succ] using
          (principal_harmonic_succ (K + L) s)
      have hright :
          harmonic (L + 1) s =
            harmonic L s + (((L + 1 : ℕ) : ℝ) ^ (-s)) :=
        principal_harmonic_succ L s
      rw [hstep, hright]
      linarith

/-- A harmonic increment is bounded by the harmonic mass of its block length. -/
theorem principal_harmonic_increment_le_block (K L : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic (K + L) s - harmonic K s ≤ harmonic L s := by
  have h := principal_harmonic_subadditive K L hs
  linarith

end
end NRRGProportionalCutoff
