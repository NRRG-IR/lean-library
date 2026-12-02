import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.AsymptoticOptimality

/-! Global exponent comparison for harmonic mass and amplification. -/
namespace NRRGProportionalCutoff
noncomputable section

/-- Harmonic mass decreases with its exponent, including negative exponents. -/
theorem principal_harmonic_antitone_exponent (C : ℕ) (a b : ℝ)
    (hab : a ≤ b) : harmonic C b ≤ harmonic C a := by
  unfold harmonic
  apply Finset.sum_le_sum
  intro r hr
  apply Real.rpow_le_rpow_of_exponent_le
  · unfold rank
    have h : 0 ≤ (r.val : ℝ) := by positivity
    linarith
  · linarith

/-- A tail weight times the head mass obeys the cross-exponent comparison. -/
theorem principal_harmonic_tail_weight_cross (C : ℕ) (x a b : ℝ)
    (hx : (C : ℝ) ≤ x) (hx0 : 0 < x) (hab : a ≤ b) :
    x ^ (-b) * harmonic C a ≤ x ^ (-a) * harmonic C b := by
  unfold harmonic
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hr0 : 0 < rank r := by unfold rank; positivity
  have hrx : rank r ≤ x := by
    apply le_trans _ hx
    unfold rank
    have h : r.val + 1 ≤ C := by omega
    exact_mod_cast h
  have hd := principal_reciprocal_power_antitone hr0 hrx
    (show 0 ≤ b - a by linarith)
  have he (y : ℝ) (hy : 0 < y) :
      y ^ (-b) = y ^ (-a) * y ^ (-(b - a)) := by
    rw [← Real.rpow_add hy]
    have h : -b = -a + -(b - a) := by ring
    rw [h]
  calc
    x ^ (-b) * rank r ^ (-a) =
        (x ^ (-a) * rank r ^ (-a)) * x ^ (-(b - a)) := by
          rw [he x hx0]; ring
    _ ≤ (x ^ (-a) * rank r ^ (-a)) * rank r ^ (-(b - a)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = x ^ (-a) * rank r ^ (-b) := by rw [he (rank r) hr0]; ring

/-- Cross-multiplied harmonic amplification comparison. -/
theorem principal_harmonic_amplification_cross (C K : ℕ) (a b : ℝ)
    (hCK : C ≤ K) (hab : a ≤ b) :
    harmonic K b * harmonic C a ≤ harmonic K a * harmonic C b := by
  induction K, hCK using Nat.le_induction with
  | base => rw [mul_comm (harmonic C b)]
  | succ K hCK ih =>
    have hx : (C : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show C ≤ K + 1 by omega)
    have h := principal_harmonic_tail_weight_cross C ((K + 1 : ℕ) : ℝ)
      a b hx (by positivity) hab
    rw [principal_harmonic_succ, principal_harmonic_succ]
    rw [add_mul, add_mul]
    exact add_le_add ih h

/-- Harmonic amplification is antitone in the exponent. -/
theorem principal_harmonic_amplification_antitone_exponent
    (C K : ℕ) (a b : ℝ) (hC : 1 ≤ C) (hCK : C ≤ K) (hab : a ≤ b) :
    harmonic K b / harmonic C b ≤ harmonic K a / harmonic C a := by
  apply (div_le_div_iff₀ (principal_harmonic_pos C b hC)
    (principal_harmonic_pos C a hC)).2
  exact principal_harmonic_amplification_cross C K a b hCK hab

end
end NRRGProportionalCutoff
