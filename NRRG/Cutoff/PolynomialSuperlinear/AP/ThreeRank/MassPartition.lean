import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.StructuralPartition
import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Factorization

/-!
# Exact three-rank mass partition

Separate diagonal/off-diagonal interactions from interactions between
pairs that are both off-diagonal. The three summands are disjoint,
and their sum is the exact three-rank AP weight mass.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

private def apThreeRankTerm (C : ℕ) {K : ℕ}
    (p q : Fin K × Fin K) : ℝ :=
  rankErrorWeight C (fun _ => (0 : ℝ)) p *
    rankErrorWeight C (fun _ => (0 : ℝ)) q

/-- Three-rank interactions whose first pair is diagonal. -/
def apThreeRankFirstDiagonalMass (C K : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if (apPairSupport p q).card = 3 ∧ p.1 = p.2 then
      apThreeRankTerm C p q else 0

/-- Three-rank interactions whose second pair is diagonal. -/
def apThreeRankSecondDiagonalMass (C K : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if (apPairSupport p q).card = 3 ∧ q.1 = q.2 then
      apThreeRankTerm C p q else 0

/-- Three-rank interactions with both pairs off-diagonal. -/
def apThreeRankBothOffDiagonalMass (C K : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if (apPairSupport p q).card = 3 ∧ p.1 ≠ p.2 ∧ q.1 ≠ q.2 then
      apThreeRankTerm C p q else 0

/-- Exact, disjoint decomposition of the three-rank class. -/
theorem apThreeRankMass_exact_partition (C K : ℕ) :
    apSupportClassWeight C K 3 =
      apThreeRankFirstDiagonalMass C K +
      apThreeRankSecondDiagonalMass C K +
      apThreeRankBothOffDiagonalMass C K := by
  classical
  unfold apSupportClassWeight apThreeRankFirstDiagonalMass
    apThreeRankSecondDiagonalMass apThreeRankBothOffDiagonalMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h3 : (apPairSupport p q).card = 3
  · by_cases hp : p.1 = p.2
    · have hq : q.1 ≠ q.2 :=
        apThreeRank_second_offdiagonal_of_first_diagonal p q h3 hp
      simp [h3, hp, hq, apThreeRankTerm]
    · by_cases hq : q.1 = q.2
      · simp [h3, hp, hq, apThreeRankTerm]
      · simp [h3, hp, hq, apThreeRankTerm]
  · simp [h3]

end
end NRRGProportionalCutoff
