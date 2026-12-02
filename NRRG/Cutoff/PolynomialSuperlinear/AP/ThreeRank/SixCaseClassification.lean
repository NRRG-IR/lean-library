import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.OrderedSupportUniqueness

/-!
# Six-case classification of descending three-rank interactions

The converse geometric classification can be sharpened to an explicit
six-case disjunction.  The three descending edges of an ordered triple
have exactly six ordered pairs of distinct edges.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Two different members of the three-edge set are one of its six
ordered cross-interactions. -/
theorem apThreeRank_edges_six_cases {K : ℕ}
    (a b c : Fin K) (p q : Fin K × Fin K)
    (hp : p ∈ apThreeRankDescendingEdges a b c)
    (hq : q ∈ apThreeRankDescendingEdges a b c)
    (hne : p ≠ q) :
    (p = (b, a) ∧ q = (c, a)) ∨
    (p = (c, a) ∧ q = (b, a)) ∨
    (p = (b, a) ∧ q = (c, b)) ∨
    (p = (c, b) ∧ q = (b, a)) ∨
    (p = (c, a) ∧ q = (c, b)) ∨
    (p = (c, b) ∧ q = (c, a)) := by
  classical
  simp only [apThreeRankDescendingEdges, Finset.mem_insert,
    Finset.mem_singleton] at hp hq
  rcases hp with hp | hp | hp <;>
    rcases hq with hq | hq | hq <;>
    simp_all

/-- Every three-rank descending off-diagonal interaction has one of
six explicit forms, for some strictly increasing triple. -/
theorem apThreeRank_descending_six_cases {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.2 < p.1) (hq : q.2 < q.1) :
    ∃ a b c : Fin K, a < b ∧ b < c ∧
      ((p = (b, a) ∧ q = (c, a)) ∨
       (p = (c, a) ∧ q = (b, a)) ∨
       (p = (b, a) ∧ q = (c, b)) ∨
       (p = (c, b) ∧ q = (b, a)) ∨
       (p = (c, a) ∧ q = (c, b)) ∨
       (p = (c, b) ∧ q = (c, a))) := by
  obtain ⟨a, b, c, hab, hbc, hpa, hqa, hne⟩ :=
    apThreeRank_descending_converse_triple p q h3 hp hq
  exact ⟨a, b, c, hab, hbc,
    apThreeRank_edges_six_cases a b c p q hpa hqa hne⟩

end
end NRRGProportionalCutoff
