import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.SixCaseClassification
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.TripleSupportBridge

/-!
# Canonical support correspondence for three-rank interactions

Every ordered pair of distinct descending edges of a strictly increasing
rank triple has exactly that triple as its support. Conversely, every
three-rank descending interaction admits such a representation, and the
ordered rank triple is unique.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The union of the endpoints of two distinct descending edges is
exactly the underlying three-rank set. -/
theorem apThreeRank_distinct_edges_support {K : ℕ}
    (a b c : Fin K) (p q : Fin K × Fin K)
    (hp : p ∈ apThreeRankDescendingEdges a b c)
    (hq : q ∈ apThreeRankDescendingEdges a b c)
    (hne : p ≠ q) :
    apPairSupport p q = ({a, b, c} : Finset (Fin K)) := by
  rcases apThreeRank_edges_six_cases a b c p q hp hq hne with
    h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact apThreeRank_support_ba_ca a b c
  · rcases h with ⟨rfl, rfl⟩
    rw [apThreeRank_support_swap]
    exact apThreeRank_support_ba_ca a b c
  · rcases h with ⟨rfl, rfl⟩
    exact apThreeRank_support_ba_cb a b c
  · rcases h with ⟨rfl, rfl⟩
    rw [apThreeRank_support_swap]
    exact apThreeRank_support_ba_cb a b c
  · rcases h with ⟨rfl, rfl⟩
    exact apThreeRank_support_ca_cb a b c
  · rcases h with ⟨rfl, rfl⟩
    rw [apThreeRank_support_swap]
    exact apThreeRank_support_ca_cb a b c

/-- Every descending three-rank interaction has a canonical increasing
triple which is its precise rank support. -/
theorem apThreeRank_descending_has_exact_triple {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.2 < p.1) (hq : q.2 < q.1) :
    ∃ a b c : Fin K, a < b ∧ b < c ∧
      apPairSupport p q = ({a, b, c} : Finset (Fin K)) ∧
      p ∈ apThreeRankDescendingEdges a b c ∧
      q ∈ apThreeRankDescendingEdges a b c := by
  obtain ⟨a, b, c, hab, hbc, hpa, hqa, hne⟩ :=
    apThreeRank_descending_converse_triple p q h3 hp hq
  exact ⟨a, b, c, hab, hbc,
    apThreeRank_distinct_edges_support a b c p q hpa hqa hne,
    hpa, hqa⟩

/-- Two increasing triples representing the same descending interaction
through distinct edges must coincide coordinatewise. -/
theorem apThreeRank_edge_representation_unique {K : ℕ}
    (p q : Fin K × Fin K)
    (a b c a' b' c' : Fin K)
    (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c')
    (hp : p ∈ apThreeRankDescendingEdges a b c)
    (hq : q ∈ apThreeRankDescendingEdges a b c)
    (hp' : p ∈ apThreeRankDescendingEdges a' b' c')
    (hq' : q ∈ apThreeRankDescendingEdges a' b' c')
    (hne : p ≠ q) :
    a = a' ∧ b = b' ∧ c = c' := by
  apply apThreeRank_ordered_triple_unique a b c a' b' c' hab hbc hab' hbc'
  exact (apThreeRank_distinct_edges_support a b c p q hp hq hne).symm.trans
    (apThreeRank_distinct_edges_support a' b' c' p q hp' hq' hne)

end
end NRRGProportionalCutoff
