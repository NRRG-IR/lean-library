import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.FullMomentEnvelope
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.GlobalLinearBound
import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.WeightTable

/-!
# Sharp three-rank envelope by eliminating zero-weight orientations

At the zero relevance vector, every increasing off-diagonal edge has
zero rank-error weight. Therefore the entire both-off-diagonal
three-rank mass equals the descending-interaction mass.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Every non-descending off-diagonal ordered pair has zero weight. -/
private theorem offdiag_not_descending_zero {C K : ℕ}
    (p : Fin K × Fin K) (hne : p.1 ≠ p.2)
    (hnot : ¬ p.2 < p.1) :
    rankErrorWeight C (fun _ => (0 : ℝ)) p = 0 := by
  have hlt : p.1 < p.2 := lt_of_le_of_ne (le_of_not_gt hnot) hne
  simpa only using rankErrorWeight_zero_of_lt (C := C) p.1 p.2 hlt

/-- All nonzero both-off-diagonal three-rank products are descending. -/
theorem apThreeRank_offdiagonal_eq_descending (C K : ℕ) :
    apThreeRankBothOffDiagonalMass C K =
      ∑ t ∈ apThreeRankDescendingInteractions K,
        apThreeRankProductWeight C t := by
  classical
  unfold apThreeRankBothOffDiagonalMass apThreeRankDescendingInteractions
  -- The right side is initially indexed by a product finset. Reindex it
  -- as nested pair sums before comparing the summands.
  conv_rhs =>
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
  simp only [apThreeRankProductWeight]
  change (∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
      if (apPairSupport p q).card = 3 ∧ p.1 ≠ p.2 ∧ q.1 ≠ q.2 then
        rankErrorWeight C (fun _ => (0 : ℝ)) p *
          rankErrorWeight C (fun _ => (0 : ℝ)) q else 0) =
    ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
      if (apPairSupport p q).card = 3 ∧ p.2 < p.1 ∧ q.2 < q.1 then
        rankErrorWeight C (fun _ => (0 : ℝ)) p *
          rankErrorWeight C (fun _ => (0 : ℝ)) q else 0
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h3 : (apPairSupport p q).card = 3
  · by_cases hp : p.1 ≠ p.2
    · by_cases hq : q.1 ≠ q.2
      · by_cases hpd : p.2 < p.1
        · by_cases hqd : q.2 < q.1
          · simp [h3, hp, hq, hpd, hqd]
          · have hz := offdiag_not_descending_zero (C := C) q hq hqd
            simp [h3, hp, hq, hpd, hqd, hz]
        · have hz := offdiag_not_descending_zero (C := C) p hp hpd
          simp [h3, hp, hq, hpd, hz]
      · have hqd : ¬ q.2 < q.1 := by
          intro h
          exact hq (ne_of_gt h)
        -- A diagonal pair cannot satisfy the descending predicate.
        simp [h3, hp, hq, hqd]
    · have hpd : ¬ p.2 < p.1 := by
        intro h
        exact hp (ne_of_gt h)
      simp [h3, hp, hpd]
  · simp [h3]

/-- Linear-plus-harmonic bound for the entire three-rank support class. -/
theorem apThreeRankMass_le_linear_add_harmonic (C K : ℕ)
    (hC : 0 < C) :
    apSupportClassWeight C K 3 ≤
      6 * (K : ℝ) / (C : ℝ) ^ 2 +
        2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
          ((K : ℝ) / (C : ℝ))) := by
  have hd := apThreeRankMass_le_offdiagonal_add_harmonic C K hC
  have ho := apThreeRank_product_global_le_six_div C K hC
  rw [apThreeRank_offdiagonal_eq_descending] at hd
  linarith

/-- The corresponding cardinality-three unconditional moment bound. -/
theorem apThreeRankMomentMass_le_linear_add_harmonic (C K : ℕ)
    (hC : 0 < C) :
    apThreeRankSamplingCoefficient C K * apSupportClassWeight C K 3 ≤
      apThreeRankSamplingCoefficient C K *
        (6 * (K : ℝ) / (C : ℝ) ^ 2 +
          2 * ((∑ r : Fin K, 1 / ((C : ℝ) * rank r)) *
            ((K : ℝ) / (C : ℝ)))) := by
  exact mul_le_mul_of_nonneg_left
    (apThreeRankMass_le_linear_add_harmonic C K hC)
    (apThreeRankSamplingCoefficient_nonneg C K)

end
end NRRGProportionalCutoff
