import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.DiscreteConcavity

/-!
# Decay of mean reciprocal-rank mass

For nonnegative exponents, the mean harmonic weight `H_K(s) / K`
is nonincreasing as the cutoff increases. The key finite inequality is
`K * H_{K+1}(s) ≤ (K+1) * H_K(s)`.
This is a scale-normalized consequence of decreasing reciprocal-rank weights.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Cross-multiplied monotonicity of mean harmonic mass, including `K = 0`. -/
theorem principal_harmonic_mean_succ_cross (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (K : ℝ) * harmonic (K + 1) s ≤
      ((K + 1 : ℕ) : ℝ) * harmonic K s := by
  have hfirst := principal_harmonic_first_block_lower K hs
  rw [principal_harmonic_succ]
  push_cast at hfirst ⊢
  nlinarith

/-- The mean reciprocal-rank mass decreases at each positive cutoff. -/
theorem principal_harmonic_mean_succ (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hK : 0 < K) :
    harmonic (K + 1) s / ((K + 1 : ℕ) : ℝ) ≤
      harmonic K s / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  apply (div_le_div_iff₀ hK1pos hKpos).2
  convert principal_harmonic_mean_succ_cross K hs using 1 <;> ring

end
end NRRGProportionalCutoff
