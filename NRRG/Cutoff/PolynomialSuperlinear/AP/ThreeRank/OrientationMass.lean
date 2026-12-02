import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.ExclusiveOverlap
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalAggregate

/-!
# Four disjoint coordinate-orientation masses

This module turns the exclusive-overlap classification into an exact
identity of finite weighted sums. No positivity or asymptotics are needed.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The contribution of one chosen shared-coordinate orientation. -/
def apThreeRankOrientationMass (C K : ℕ) (i : Fin 4) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if (apPairSupport p q).card = 3 ∧ p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧
      (if i.val = 0 then p.1 = q.1
       else if i.val = 1 then p.1 = q.2
       else if i.val = 2 then p.2 = q.1
       else p.2 = q.2) then
      rankErrorWeight C (fun _ => (0 : ℝ)) p *
        rankErrorWeight C (fun _ => (0 : ℝ)) q
    else 0

/-- The four coordinate orientations exactly exhaust the off-diagonal mass. -/
theorem apThreeRank_offdiagonal_four_orientation_partition (C K : ℕ) :
    apThreeRankBothOffDiagonalMass C K =
      apThreeRankOrientationMass C K ⟨0, by decide⟩ +
      apThreeRankOrientationMass C K ⟨1, by decide⟩ +
      apThreeRankOrientationMass C K ⟨2, by decide⟩ +
      apThreeRankOrientationMass C K ⟨3, by decide⟩ := by
  classical
  unfold apThreeRankBothOffDiagonalMass apThreeRankOrientationMass
  simp only [reduceCtorEq, ↓reduceIte]
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  -- Expose the private abbreviation from the imported mass partition.
  -- It is definitionally equal to the product of the two rank weights.
  change
    (if (apPairSupport p q).card = 3 ∧ p.1 ≠ p.2 ∧ q.1 ≠ q.2 then
      rankErrorWeight C (fun _ => (0 : ℝ)) p *
        rankErrorWeight C (fun _ => (0 : ℝ)) q else 0) = _
  by_cases h3 : (apPairSupport p q).card = 3
  · by_cases hp : p.1 = p.2
    · simp [h3, hp]
    · by_cases hq : q.1 = q.2
      · simp [h3, hq]
      · obtain ⟨hex, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩ :=
          apThreeRank_offdiagonal_exactly_one_orientation p q h3 hp hq
        rcases hex with h | h | h | h
        · have hn₂ : p.1 ≠ q.2 := by
            intro e; exact h₁₂ ⟨h, e⟩
          have hn₃ : p.2 ≠ q.1 := by
            intro e; exact h₁₃ ⟨h, e⟩
          have hn₄ : p.2 ≠ q.2 := by
            intro e; exact h₁₄ ⟨h, e⟩
          simp [h3, hq, h, hn₃, hn₄, eq_comm]
        · have hn₁ : p.1 ≠ q.1 := by
            intro e; exact h₁₂ ⟨e, h⟩
          have hn₃ : p.2 ≠ q.1 := by
            intro e; exact h₂₃ ⟨h, e⟩
          have hn₄ : p.2 ≠ q.2 := by
            intro e; exact h₂₄ ⟨h, e⟩
          simp [h3, hq, h, hn₃, hn₄, eq_comm]
        · have hn₁ : p.1 ≠ q.1 := by
            intro e; exact h₁₃ ⟨e, h⟩
          have hn₂ : p.1 ≠ q.2 := by
            intro e; exact h₂₃ ⟨e, h⟩
          have hn₄ : p.2 ≠ q.2 := by
            intro e; exact h₃₄ ⟨h, e⟩
          simp [h3, hq, h, hn₁, hn₂, eq_comm]
        · have hn₁ : p.1 ≠ q.1 := by
            intro e; exact h₁₄ ⟨e, h⟩
          have hn₂ : p.1 ≠ q.2 := by
            intro e; exact h₂₄ ⟨e, h⟩
          have hn₃ : p.2 ≠ q.1 := by
            intro e; exact h₃₄ ⟨e, h⟩
          simp [h3, hq, h, hn₁, hn₂, eq_comm]
  · simp [h3]

end
end NRRGProportionalCutoff
