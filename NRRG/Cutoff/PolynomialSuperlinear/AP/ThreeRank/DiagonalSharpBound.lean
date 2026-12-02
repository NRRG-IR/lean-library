import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalRestriction

/-!
# Sharp harmonic envelope for the diagonal three-rank contribution

A diagonal restriction on an ordered pair is equivalent to summing over
one rank. Combining this reindexing with the previously proved unrestricted
factorization bounds the three-rank diagonal mass by K times a harmonic sum.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Restricting the first factor to diagonal pairs amounts to a single-rank sum. -/
theorem apDiagonalPairSum_eq_rankSum (C K : ℕ) :
    (∑ p : Fin K × Fin K,
      if p.1 = p.2 then
        rankErrorWeight C (fun _ => (0 : ℝ)) p else 0) =
    ∑ r : Fin K, rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) := by
  classical
  simp only [Fintype.sum_prod_type]
  simp

/-- The unrestricted double mass is exactly the diagonal envelope. -/
theorem apFirstDiagonalDoubleMass_eq_unrestricted (C K : ℕ) :
    apFirstDiagonalDoubleMass C K =
      apFirstDiagonalUnrestrictedMass C K := by
  rw [apFirstDiagonalDoubleMass_factor, apDiagonalPairSum_eq_rankSum]
  rfl

/-- Sharp finite harmonic envelope for the first-diagonal three-rank mass. -/
theorem apThreeRank_first_diagonal_harmonic_bound
    (C K : ℕ) (hC : 0 < C) :
    apThreeRankFirstDiagonalMass C K ≤
      (∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
        ((K : ℝ) / (C : ℝ)) := by
  calc
    apThreeRankFirstDiagonalMass C K
        ≤ apFirstDiagonalDoubleMass C K :=
          apThreeRank_first_diagonal_le_double C K
    _ = apFirstDiagonalUnrestrictedMass C K :=
          apFirstDiagonalDoubleMass_eq_unrestricted C K
    _ = _ := apFirstDiagonalUnrestrictedMass_reciprocal C K hC

/-- By symmetry, the second-diagonal class has the same harmonic envelope. -/
theorem apThreeRank_second_diagonal_harmonic_bound
    (C K : ℕ) (hC : 0 < C) :
    apThreeRankSecondDiagonalMass C K ≤
      (∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
        ((K : ℝ) / (C : ℝ)) := by
  rw [← apThreeRank_diagonal_masses_equal C K]
  exact apThreeRank_first_diagonal_harmonic_bound C K hC

end
end NRRGProportionalCutoff
