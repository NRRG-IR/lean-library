import NRRG.Cutoff.PolynomialSuperlinear.AP.HigherSupport.ExplicitBound

/-!
# Geometry of the three-rank AP support class

Three distinct ranks cannot arise from two diagonal ordered pairs.
If both ordered pairs are off-diagonal, their rank sets must overlap.
These are the two structural alternatives needed for a support-sensitive
three-rank moment estimate.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Two diagonal ordered pairs involve at most two distinct ranks. -/
theorem apPairSupport_diagonal_diagonal_card_le_two {K : ℕ}
    (a b : Fin K) :
    (apPairSupport (a, a) (b, b)).card ≤ 2 := by
  rw [apPairSupport_diag_diag_eq]
  exact apTwoRanks_card_le_two a b

/-- A three-rank term cannot have both ordered pairs diagonal. -/
theorem apThreeRank_not_both_diagonal {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3) :
    p.1 ≠ p.2 ∨ q.1 ≠ q.2 := by
  by_contra h
  push Not at h
  rcases h with ⟨hp, hq⟩
  have hle : (apPairSupport p q).card ≤ 2 := by
    cases p with
    | mk a b =>
      cases q with
      | mk c d =>
        dsimp at hp hq
        subst b
        subst d
        exact apPairSupport_diagonal_diagonal_card_le_two a c
  omega

/-- If the first pair is diagonal, the second must be off-diagonal
in a three-rank contribution. -/
theorem apThreeRank_second_offdiagonal_of_first_diagonal {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 = p.2) : q.1 ≠ q.2 := by
  rcases apThreeRank_not_both_diagonal p q h3 with h | h
  · exact False.elim (h hp)
  · exact h

/-- Symmetrically, a diagonal second pair forces an off-diagonal first pair. -/
theorem apThreeRank_first_offdiagonal_of_second_diagonal {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hq : q.1 = q.2) : p.1 ≠ p.2 := by
  rcases apThreeRank_not_both_diagonal p q h3 with h | h
  · exact h
  · exact False.elim (h hq)

end
end NRRGProportionalCutoff
