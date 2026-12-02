import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.ZeroAsymptotics

/-!
# Finite harmonic growth bounds

This module begins the nonzero-exponent harmonic analysis. It proves an exact
one-step recursion, monotonicity in the cutoff, and a uniform linear bound for
nonnegative reciprocal-rank exponents. No asymptotic equivalence is asserted.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The harmonic mass gains precisely the weight of the new last rank. -/
theorem principal_harmonic_succ (K : ℕ) (s : ℝ) :
    harmonic (K + 1) s = harmonic K s + ((K + 1 : ℕ) : ℝ) ^ (-s) := by
  unfold harmonic
  rw [Fin.sum_univ_castSucc]
  simp only [rank, Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]

/-- Harmonic mass is nondecreasing as the rank cutoff grows. -/
theorem principal_harmonic_mono_cutoff (s : ℝ) :
    Monotone (fun K : ℕ => harmonic K s) := by
  apply monotone_nat_of_le_succ
  intro K
  rw [principal_harmonic_succ]
  have hw : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (-s) :=
    Real.rpow_nonneg (by positivity) _
  linarith

/-- For nonnegative exponents, every rank weight is at most one. -/
theorem principal_rank_weight_le_one {K : ℕ} (r : Fin K)
    {s : ℝ} (hs : 0 ≤ s) : rank r ^ (-s) ≤ 1 := by
  have hr : 1 ≤ rank r := by
    unfold rank
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le r.val))
  have hpow : (1 : ℝ) ^ s ≤ rank r ^ s := by
    exact Real.rpow_le_rpow (by norm_num) hr hs
  have hbase : 0 < rank r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hr
  have hpos : 0 < rank r ^ s :=
    Real.rpow_pos_of_pos hbase _
  have hrecip : (rank r ^ s)⁻¹ ≤ (1 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hpos).2
    have hone : (1 : ℝ) ^ s = 1 := by simp
    simpa only [hone, one_mul] using hpow
  calc
    rank r ^ (-s) = (rank r ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hbase)]
    _ ≤ 1 := hrecip

/-- The harmonic mass is at most the cutoff for nonnegative exponents. -/
theorem principal_harmonic_le_cutoff (K : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    harmonic K s ≤ (K : ℝ) := by
  calc
    harmonic K s = ∑ r : Fin K, rank r ^ (-s) := rfl
    _ ≤ ∑ _r : Fin K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact principal_rank_weight_le_one r hs
    _ = (K : ℝ) := by simp

end
end NRRGProportionalCutoff
