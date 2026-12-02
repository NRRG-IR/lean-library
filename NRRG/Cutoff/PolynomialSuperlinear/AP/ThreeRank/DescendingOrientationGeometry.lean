import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.TripleSupportBridge
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.ExclusiveOverlap

/-!
# Descending three-rank interactions: orientation geometry

For nonzero off-diagonal AP weights, both ordered pairs are strictly
 descending. The mixed orientations therefore determine a strict chain
 of all three ranks. The equal-head and equal-tail orientations have
 distinct opposite endpoints. These are the geometric ingredients for
 the converse direction of the triple reindexing.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- A shared head forces distinct tails in the three-rank class. -/
theorem apThreeRank_shared_head_distinct_tails {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (h : p.1 = q.1) : p.2 ≠ q.2 := by
  obtain ⟨_, _, _, hbad, _, _, _⟩ :=
    apThreeRank_offdiagonal_exactly_one_orientation p q h3 hp hq
  intro he
  exact hbad ⟨h, he⟩

/-- A shared tail forces distinct heads in the three-rank class. -/
theorem apThreeRank_shared_tail_distinct_heads {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (h : p.2 = q.2) : p.1 ≠ q.1 := by
  obtain ⟨_, _, _, hbad, _, _, _⟩ :=
    apThreeRank_offdiagonal_exactly_one_orientation p q h3 hp hq
  intro he
  exact hbad ⟨he, h⟩

/-- Orientation (1,2): the first pair's head is the second pair's tail.
    Both pairs descending implies a strictly increasing three-rank chain. -/
theorem apThreeRank_mixed12_strict_chain {K : ℕ}
    (p q : Fin K × Fin K)
    (hp : p.2 < p.1) (hq : q.2 < q.1)
    (h : p.1 = q.2) :
    p.2 < p.1 ∧ p.1 < q.1 ∧ p.2 < q.1 := by
  refine ⟨hp, ?_, ?_⟩
  · simpa [← h] using hq
  · exact lt_trans hp (by simpa [← h] using hq)

/-- Orientation (2,1) is the reversed version of the same chain. -/
theorem apThreeRank_mixed21_strict_chain {K : ℕ}
    (p q : Fin K × Fin K)
    (hp : p.2 < p.1) (hq : q.2 < q.1)
    (h : p.2 = q.1) :
    q.2 < q.1 ∧ q.1 < p.1 ∧ q.2 < p.1 := by
  refine ⟨hq, ?_, ?_⟩
  · simpa [h] using hp
  · exact lt_trans hq (by simpa [h] using hp)

/-- Orientation (1,1): the common head lies above two distinct tails. -/
theorem apThreeRank_shared_head_descending {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.2 < p.1) (hq : q.2 < q.1)
    (h : p.1 = q.1) :
    p.2 < p.1 ∧ q.2 < p.1 ∧ p.2 ≠ q.2 := by
  refine ⟨hp, ?_, ?_⟩
  · simpa [← h] using hq
  · exact apThreeRank_shared_head_distinct_tails p q h3
      (ne_of_gt hp) (ne_of_gt hq) h

/-- Orientation (2,2): the common tail lies below two distinct heads. -/
theorem apThreeRank_shared_tail_descending {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.2 < p.1) (hq : q.2 < q.1)
    (h : p.2 = q.2) :
    p.2 < p.1 ∧ p.2 < q.1 ∧ p.1 ≠ q.1 := by
  refine ⟨hp, ?_, ?_⟩
  · simpa [h] using hq
  · exact apThreeRank_shared_tail_distinct_heads p q h3
      (ne_of_gt hp) (ne_of_gt hq) h

end
end NRRGProportionalCutoff
