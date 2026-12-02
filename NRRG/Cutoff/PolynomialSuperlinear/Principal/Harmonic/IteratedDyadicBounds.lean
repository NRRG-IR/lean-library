import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.DyadicDoubling

/-!
# Iterated dyadic harmonic growth

The one-step dyadic sandwich propagates to all integer dyadic scales:
for `s ≥ 0`, `H_K(s) ≤ H_(2^n K)(s) ≤ 2^n H_K(s)`.
This is a global, uniform scaling estimate, not yet the sharp power-sum
asymptotic `H_K(s) ~ K^(1-s)/(1-s)`.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Iterating the dyadic doubling inequality gives a uniform bound at
all dyadic scales. -/
theorem principal_harmonic_iterated_dyadic_upper (K n : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic ((2 : ℕ) ^ n * K) s ≤
      (2 : ℝ) ^ n * harmonic K s := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hstep := principal_harmonic_dyadic_le_two_mul
        ((2 : ℕ) ^ n * K) hs
      have hnonneg : (0 : ℝ) ≤ 2 := by norm_num
      have hscaled := mul_le_mul_of_nonneg_left ih hnonneg
      have hcast :
          (2 : ℕ) ^ (n + 1) * K = 2 * ((2 : ℕ) ^ n * K) := by
        simp [pow_succ, mul_comm, mul_left_comm]
      rw [hcast, pow_succ]
      calc
        harmonic (2 * ((2 : ℕ) ^ n * K)) s
            ≤ 2 * harmonic ((2 : ℕ) ^ n * K) s := hstep
        _ ≤ 2 * ((2 : ℝ) ^ n * harmonic K s) := hscaled
        _ = (2 : ℝ) ^ n * 2 * harmonic K s := by ring

/-- Increasing a cutoff by a dyadic factor cannot decrease harmonic mass. -/
theorem principal_harmonic_iterated_dyadic_lower (K n : ℕ) (s : ℝ) :
    harmonic K s ≤ harmonic ((2 : ℕ) ^ n * K) s := by
  apply principal_harmonic_mono_cutoff s
  have hpow : 0 < (2 : ℕ) ^ n := by positivity
  have hone : 1 ≤ (2 : ℕ) ^ n := by omega
  have hle := Nat.mul_le_mul_right K hone
  simpa only [one_mul] using hle

/-- The full iterated dyadic sandwich. -/
theorem principal_harmonic_iterated_dyadic_sandwich (K n : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic K s ≤ harmonic ((2 : ℕ) ^ n * K) s ∧
      harmonic ((2 : ℕ) ^ n * K) s ≤
        (2 : ℝ) ^ n * harmonic K s := by
  exact ⟨principal_harmonic_iterated_dyadic_lower K n s,
    principal_harmonic_iterated_dyadic_upper K n hs⟩

end
end NRRGProportionalCutoff
