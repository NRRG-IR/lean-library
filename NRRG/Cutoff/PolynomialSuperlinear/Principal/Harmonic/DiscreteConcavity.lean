import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.Subadditivity

/-!
# Discrete concavity of harmonic mass

For every nonnegative reciprocal-rank exponent, successive harmonic increments
are decreasing. Consequently, harmonic mass is discretely concave in its cutoff.
The result is an algebraic counterpart of the decreasing-integrand hypothesis
used in the forthcoming integral comparison.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The harmonic increment at a later cutoff does not exceed that at an earlier cutoff. -/
theorem principal_harmonic_increment_antitone (K L : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hKL : K ≤ L) :
    harmonic (L + 1) s - harmonic L s ≤
      harmonic (K + 1) s - harmonic K s := by
  rw [principal_harmonic_succ, principal_harmonic_succ]
  have hweight :
      (((L + 1 : ℕ) : ℝ) ^ (-s)) ≤
        (((K + 1 : ℕ) : ℝ) ^ (-s)) := by
    apply principal_reciprocal_power_antitone (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hKL 1) hs
  simpa only [add_sub_cancel_left] using hweight

/-- The second forward difference of harmonic mass is nonpositive. -/
theorem principal_harmonic_discrete_concavity (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic (K + 2) s + harmonic K s ≤
      2 * harmonic (K + 1) s := by
  have h := principal_harmonic_increment_antitone K (K + 1) hs
    (Nat.le_succ K)
  have heq : K + 1 + 1 = K + 2 := by omega
  rw [heq] at h
  linarith

/-- Consecutive harmonic blocks of the same length have decreasing mass. -/
theorem principal_harmonic_equal_block_diminishing
    (K L n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hKL : K ≤ L) :
    harmonic (L + n) s - harmonic L s ≤
      harmonic (K + n) s - harmonic K s := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep := principal_harmonic_increment_antitone
        (K + n) (L + n) hs (Nat.add_le_add_right hKL n)
      have hK : K + (n + 1) = K + n + 1 := by omega
      have hL : L + (n + 1) = L + n + 1 := by omega
      rw [hK, hL]
      linarith

end
end NRRGProportionalCutoff
