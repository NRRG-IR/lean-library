import NRRG.Cutoff.PolynomialSuperlinear.Principal.Core.RankPairExpansion

/-!
# Diagonal and off-diagonal decomposition of the principal NRRG moment

The ordered rank-pair sum splits into a diagonal sum and an ordered
sum over distinct ranks. No probability or asymptotic assumptions are used.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A finite square separates into diagonal and ordered distinct pairs. -/
theorem rank_pair_sum_diagonal_offDiagonal {K : ℕ}
    (hits : Finset (Fin K)) (s : ℝ) :
    (∑ r ∈ hits, ∑ t ∈ hits,
      rank r ^ (-s) * rank t ^ (-s)) =
      (∑ r ∈ hits, (rank r ^ (-s)) ^ 2) +
      (∑ r ∈ hits, ∑ t ∈ hits.erase r,
        rank r ^ (-s) * rank t ^ (-s)) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hsplit := Finset.sum_erase_add (s := hits)
    (f := fun t => rank r ^ (-s) * rank t ^ (-s)) hr
  rw [add_comm] at hsplit
  rw [← hsplit]
  ring

/-- The squared NRRG score splits into diagonal and ordered off-diagonal terms. -/
theorem nrrg_sq_eq_diagonal_offDiagonal (C K : ℕ) (s : ℝ)
    (hits : Finset (Fin K)) :
    (nrrg C s hits) ^ 2 =
      ((∑ r ∈ hits, (rank r ^ (-s)) ^ 2) +
        (∑ r ∈ hits, ∑ t ∈ hits.erase r,
          rank r ^ (-s) * rank t ^ (-s))) /
        (harmonic (min C K) s) ^ 2 := by
  rw [nrrg_sq_eq_rank_pair_sum]
  rw [rank_pair_sum_diagonal_offDiagonal]

end
end NRRGProportionalCutoff
