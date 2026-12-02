import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalEnvelope

/-!
# Removing the three-rank restriction from diagonal interactions

This module proves the finite monotonicity step: because every product
of zero-score AP weights is nonnegative, restricting to support cardinality
three cannot increase the diagonal interaction mass.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The diagonal-restricted but support-unrestricted double sum. -/
def apFirstDiagonalDoubleMass (C K : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if p.1 = p.2 then
      rankErrorWeight C (fun _ => (0 : ℝ)) p *
        rankErrorWeight C (fun _ => (0 : ℝ)) q
    else 0

/-- Dropping the three-rank condition can only increase the mass. -/
theorem apThreeRank_first_diagonal_le_double (C K : ℕ) :
    apThreeRankFirstDiagonalMass C K ≤
      apFirstDiagonalDoubleMass C K := by
  classical
  unfold apThreeRankFirstDiagonalMass apFirstDiagonalDoubleMass
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  by_cases hp : p.1 = p.2
  · by_cases h3 : (apPairSupport p q).card = 3
    · simp only [ite_eq_left (And.intro h3 hp), ite_eq_left hp]
      exact le_refl _
    · simp [hp, h3, rankErrorWeight_zero_mul_nonneg p q]
  · simp [hp]

/-- A diagonal restriction of the first factor commutes with the unrestricted
    second-factor summation. -/
theorem apFirstDiagonalDoubleMass_factor (C K : ℕ) :
    apFirstDiagonalDoubleMass C K =
      (∑ p : Fin K × Fin K,
        if p.1 = p.2 then
          rankErrorWeight C (fun _ => (0 : ℝ)) p else 0) *
      (∑ q : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) q) := by
  classical
  unfold apFirstDiagonalDoubleMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs <;> simp

end
end NRRGProportionalCutoff
