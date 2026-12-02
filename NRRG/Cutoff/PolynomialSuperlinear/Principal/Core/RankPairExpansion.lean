import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.OriginalMSETransfer

/-!
# Exact rank-pair expansion of the NRRG principal second moment

The square of the finite reciprocal-rank numerator is a double sum over
ordered pairs of relevant ranks. This is an exact finite identity and
introduces no asymptotic hypotheses.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Squaring a finite rank-weight sum gives the ordered rank-pair sum. -/
theorem rank_weight_sum_sq_eq_pair_sum {K : ℕ}
    (hits : Finset (Fin K)) (s : ℝ) :
    (∑ r ∈ hits, rank r ^ (-s)) ^ 2 =
      ∑ r ∈ hits, ∑ t ∈ hits,
        rank r ^ (-s) * rank t ^ (-s) := by
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Exact ordered-pair representation of the squared NRRG score. -/
theorem nrrg_sq_eq_rank_pair_sum (C K : ℕ) (s : ℝ)
    (hits : Finset (Fin K)) :
    (nrrg C s hits) ^ 2 =
      (∑ r ∈ hits, ∑ t ∈ hits,
        rank r ^ (-s) * rank t ^ (-s)) /
        (harmonic (min C K) s) ^ 2 := by
  unfold nrrg
  rw [div_pow, rank_weight_sum_sq_eq_pair_sum]

end
end NRRGProportionalCutoff
