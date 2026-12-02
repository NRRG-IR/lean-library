import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DescendingOrientationGeometry

/-!
# Converse classification of descending three-rank AP interactions

Every pair of distinct, strictly descending rank pairs whose joint support
has three elements is drawn from the three descending edges of one strictly
ordered rank triple.  This is the converse to the six-interaction support
bridge and is the geometric basis for a finite-sum reindexing.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The three strictly descending edges of an ordered rank triple. -/
def apThreeRankDescendingEdges {K : ℕ} (a b c : Fin K) :
    Finset (Fin K × Fin K) :=
  {(b, a), (c, a), (c, b)}

/-- Converse classification: every descending off-diagonal interaction
with three-rank support comes from one ordered triple, and its two pairs
are distinct edges of that triple. -/
theorem apThreeRank_descending_converse_triple {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.2 < p.1) (hq : q.2 < q.1) :
    ∃ a b c : Fin K, a < b ∧ b < c ∧
      p ∈ apThreeRankDescendingEdges a b c ∧
      q ∈ apThreeRankDescendingEdges a b c ∧ p ≠ q := by
  classical
  have hpn : p.1 ≠ p.2 := ne_of_gt hp
  have hqn : q.1 ≠ q.2 := ne_of_gt hq
  have hneq : p ≠ q := by
    intro he
    subst q
    have htwo : (apPairSupport p p).card = 2 := by
      simp [apPairSupport, hpn]
    omega
  obtain ⟨hor, _, _, _, _, _, _⟩ :=
    apThreeRank_offdiagonal_exactly_one_orientation p q h3 hpn hqn
  rcases hor with h11 | h12 | h21 | h22
  · have htail := apThreeRank_shared_head_distinct_tails p q h3 hpn hqn h11
    rcases lt_or_gt_of_ne htail with hlt | hgt
    · refine ⟨p.2, q.2, p.1, hlt, (by simpa [h11] using hq), ?_, ?_, hneq⟩
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]
    · refine ⟨q.2, p.2, p.1, hgt, ?_, ?_, ?_, hneq⟩
      · exact hp
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]
  · refine ⟨p.2, p.1, q.1, hp, ?_, ?_, ?_, hneq⟩
    · simpa [← h12] using hq
    · rcases p with ⟨px, py⟩
      rcases q with ⟨qx, qy⟩
      simp_all [apThreeRankDescendingEdges]
    · rcases p with ⟨px, py⟩
      rcases q with ⟨qx, qy⟩
      simp_all [apThreeRankDescendingEdges]
  · refine ⟨q.2, q.1, p.1, hq, ?_, ?_, ?_, hneq⟩
    · simpa [h21] using hp
    · rcases p with ⟨px, py⟩
      rcases q with ⟨qx, qy⟩
      simp_all [apThreeRankDescendingEdges]
    · rcases p with ⟨px, py⟩
      rcases q with ⟨qx, qy⟩
      simp_all [apThreeRankDescendingEdges]
  · have hhead := apThreeRank_shared_tail_distinct_heads p q h3 hpn hqn h22
    rcases lt_or_gt_of_ne hhead with hlt | hgt
    · refine ⟨p.2, p.1, q.1, hp, hlt, ?_, ?_, hneq⟩
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]
    · refine ⟨q.2, q.1, p.1, hq, hgt, ?_, ?_, hneq⟩
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]
      · rcases p with ⟨px, py⟩
        rcases q with ⟨qx, qy⟩
        simp_all [apThreeRankDescendingEdges]

end
end NRRGProportionalCutoff
