import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.Overlap

/-!
# Exhaustive structural alternatives for three-rank AP interactions

Every three-rank interaction belongs to one of three cases:
* first pair diagonal and second off-diagonal;
* second pair diagonal and first off-diagonal;
* both pairs off-diagonal, with a shared coordinate.

The alternatives are mutually exclusive because the first two require a
specified diagonal pair and the third requires both pairs off-diagonal.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Exhaustive classification of interactions whose joint support has three ranks. -/
theorem apThreeRank_structural_partition {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3) :
    (p.1 = p.2 ∧ q.1 ≠ q.2) ∨
    (p.1 ≠ p.2 ∧ q.1 = q.2) ∨
    (p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧
      (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2)) := by
  by_cases hp : p.1 = p.2
  · exact Or.inl ⟨hp, apThreeRank_second_offdiagonal_of_first_diagonal p q h3 hp⟩
  · by_cases hq : q.1 = q.2
    · exact Or.inr (Or.inl ⟨hp, hq⟩)
    · exact Or.inr (Or.inr
        ⟨hp, hq, apThreeRank_offdiagonal_share_coordinate p q h3 hp hq⟩)

/-- In the both-off-diagonal case the coordinate supports intersect. -/
theorem apThreeRank_offdiagonal_inter_nonempty {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (({p.1, p.2} : Finset (Fin K)) ∩ {q.1, q.2}).Nonempty := by
  classical
  rcases apThreeRank_offdiagonal_share_coordinate p q h3 hp hq with
    h | h | h | h
  · refine ⟨p.1, ?_⟩
    simp [h]
  · refine ⟨p.1, ?_⟩
    simp [h]
  · refine ⟨p.2, ?_⟩
    simp [h]
  · refine ⟨p.2, ?_⟩
    simp [h]

end
end NRRGProportionalCutoff
