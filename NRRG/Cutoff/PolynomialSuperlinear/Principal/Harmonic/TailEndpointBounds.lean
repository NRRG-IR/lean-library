import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.TailIdentity

/-!
# Harmonic tail endpoint bounds

Reciprocal-rank weights are antitone in the rank for nonnegative exponents.
The exact harmonic tail is therefore bounded by its endpoint weights times
its length. These are finite, exponent-sensitive estimates preparing integral
comparison.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- For nonnegative exponents, positive reciprocal-power weights decrease
    as their positive bases increase. -/
theorem principal_reciprocal_power_antitone
    {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpow : a ^ s ≤ b ^ s :=
    Real.rpow_le_rpow (le_of_lt ha) hab hs
  have hapos : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have hbpos : 0 < b ^ s := Real.rpow_pos_of_pos hb _
  have hinv : (b ^ s)⁻¹ ≤ (a ^ s)⁻¹ := by
    apply (inv_le_inv₀ hbpos hapos).2
    exact hpow
  calc
    b ^ (-s) = (b ^ s)⁻¹ := by rw [Real.rpow_neg (le_of_lt hb)]
    _ ≤ (a ^ s)⁻¹ := hinv
    _ = a ^ (-s) := by rw [Real.rpow_neg (le_of_lt ha)]

/-- Every weight in a harmonic tail lies between the last and first weights. -/
theorem principal_harmonic_tail_term_endpoints
    (K n j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hj : j < n) :
    (((K + n : ℕ) : ℝ) ^ (-s)) ≤
      (((K + j + 1 : ℕ) : ℝ) ^ (-s)) ∧
    (((K + j + 1 : ℕ) : ℝ) ^ (-s)) ≤
      (((K + 1 : ℕ) : ℝ) ^ (-s)) := by
  have hfirst : K + 1 ≤ K + j + 1 := by omega
  have hlast : K + j + 1 ≤ K + n := by omega
  constructor
  · apply principal_reciprocal_power_antitone (by positivity)
      (by exact_mod_cast hlast) hs
  · apply principal_reciprocal_power_antitone (by positivity)
      (by exact_mod_cast hfirst) hs

/-- The harmonic tail is bounded by its length times its endpoint weights. -/
theorem principal_harmonic_tail_endpoint_bounds (K n : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (n : ℝ) * (((K + n : ℕ) : ℝ) ^ (-s)) ≤
      harmonic (K + n) s - harmonic K s ∧
    harmonic (K + n) s - harmonic K s ≤
      (n : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-s)) := by
  have htail := principal_harmonic_add_tail K n s
  have hsum : harmonic (K + n) s - harmonic K s =
      ∑ j ∈ Finset.range n, (((K + j + 1 : ℕ) : ℝ) ^ (-s)) := by
    linarith
  rw [hsum]
  constructor
  · calc
      (n : ℝ) * (((K + n : ℕ) : ℝ) ^ (-s)) =
          ∑ _j ∈ Finset.range n, (((K + n : ℕ) : ℝ) ^ (-s)) := by simp
      _ ≤ ∑ j ∈ Finset.range n, (((K + j + 1 : ℕ) : ℝ) ^ (-s)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (principal_harmonic_tail_term_endpoints K n j hs
          (Finset.mem_range.mp hj)).1
  · calc
      (∑ j ∈ Finset.range n, (((K + j + 1 : ℕ) : ℝ) ^ (-s))) ≤
          ∑ _j ∈ Finset.range n, (((K + 1 : ℕ) : ℝ) ^ (-s)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (principal_harmonic_tail_term_endpoints K n j hs
          (Finset.mem_range.mp hj)).2
      _ = (n : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-s)) := by simp

end
end NRRGProportionalCutoff
