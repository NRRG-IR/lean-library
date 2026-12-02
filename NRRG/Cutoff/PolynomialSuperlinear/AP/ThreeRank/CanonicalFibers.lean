import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.CanonicalSupportCorrespondence

/-!
# Canonical finite fibers of descending three-rank interactions

For each strictly ordered rank triple, its fiber consists of the ordered
pairs of distinct descending edges. The fiber has exactly that triple as
its support, and fibers indexed by different ordered triples are disjoint.
These facts prepare the exact finite-sum reindexing of three-rank AP mass.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The finite fiber of the six ordered interactions supported on a triple. -/
def apThreeRankDescendingFiber {K : ℕ} (a b c : Fin K) :
    Finset ((Fin K × Fin K) × (Fin K × Fin K)) :=
  Finset.univ.filter (fun t =>
    t.1 ∈ apThreeRankDescendingEdges a b c ∧
    t.2 ∈ apThreeRankDescendingEdges a b c ∧ t.1 ≠ t.2)

/-- Membership in a canonical fiber is precisely membership of both
edges together with their inequality. -/
theorem mem_apThreeRankDescendingFiber_iff {K : ℕ}
    (a b c : Fin K) (p q : Fin K × Fin K) :
    (p, q) ∈ apThreeRankDescendingFiber a b c ↔
      p ∈ apThreeRankDescendingEdges a b c ∧
      q ∈ apThreeRankDescendingEdges a b c ∧ p ≠ q := by
  simp [apThreeRankDescendingFiber]

/-- Every element of a fiber has exactly the indicated rank support. -/
theorem apThreeRank_fiber_support {K : ℕ}
    (a b c : Fin K) (p q : Fin K × Fin K)
    (h : (p, q) ∈ apThreeRankDescendingFiber a b c) :
    apPairSupport p q = ({a, b, c} : Finset (Fin K)) := by
  obtain ⟨hp, hq, hne⟩ :=
    (mem_apThreeRankDescendingFiber_iff a b c p q).mp h
  exact apThreeRank_distinct_edges_support a b c p q hp hq hne

/-- Distinct strictly increasing triples have disjoint interaction fibers:
there is no double counting across canonical support classes. -/
theorem apThreeRank_fibers_disjoint {K : ℕ}
    (a b c a' b' c' : Fin K)
    (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c')
    (hne : (a, b, c) ≠ (a', b', c')) :
    Disjoint (apThreeRankDescendingFiber a b c)
      (apThreeRankDescendingFiber a' b' c') := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  obtain ⟨hp, hq, hpq⟩ :=
    (mem_apThreeRankDescendingFiber_iff a b c t.1 t.2).mp ht
  obtain ⟨hp', hq', _⟩ :=
    (mem_apThreeRankDescendingFiber_iff a' b' c' t.1 t.2).mp ht'
  obtain ⟨ha, hb, hc⟩ :=
    apThreeRank_edge_representation_unique t.1 t.2
      a b c a' b' c' hab hbc hab' hbc' hp hq hp' hq' hpq
  apply hne
  simp [ha, hb, hc]

/-- Every descending three-rank interaction belongs to a canonical
fiber indexed by a strictly increasing triple. -/
theorem apThreeRank_descending_mem_fiber {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.2 < p.1) (hq : q.2 < q.1) :
    ∃ a b c : Fin K, a < b ∧ b < c ∧
      (p, q) ∈ apThreeRankDescendingFiber a b c := by
  obtain ⟨a, b, c, hab, hbc, hpa, hqa, hne⟩ :=
    apThreeRank_descending_converse_triple p q h3 hp hq
  exact ⟨a, b, c, hab, hbc,
    (mem_apThreeRankDescendingFiber_iff a b c p q).mpr
      ⟨hpa, hqa, hne⟩⟩

end
end NRRGProportionalCutoff
