import NRRG.Cutoff.PolynomialSuperlinear.Principal.Conditional.HarmonicReduction

/-!
# Boundary hit-count identities for the principal NRRG second moment

At zero hits the score vanishes. At one hit the off-diagonal term
vanishes exactly, leaving only the diagonal rank-weight energy.
These are finite identities and require no asymptotic assumptions.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The zero-hit conditional principal moment is exactly zero. -/
theorem maskMean_nrrg_sq_zero_hits (C K : ℕ) (s : ℝ) :
    maskMean K 0 (fun R => (nrrg C s R) ^ 2) = 0 := by
  rw [maskMean_nrrg_sq_harmonic_reduction C K 0 s (Nat.zero_le K)]
  simp

/-- With exactly one hit, only diagonal rank pairs contribute. -/
theorem maskMean_nrrg_sq_one_hit (C K : ℕ) (s : ℝ)
    (hK : 1 ≤ K) :
    maskMean K 1 (fun R => (nrrg C s R) ^ 2) =
      (((1 : ℝ) / (K : ℝ)) *
        (∑ r : Fin K, (rank r ^ (-s)) ^ 2)) /
        (harmonic (min C K) s) ^ 2 := by
  rw [maskMean_nrrg_sq_harmonic_reduction C K 1 s hK]
  norm_num

end
end NRRGProportionalCutoff
