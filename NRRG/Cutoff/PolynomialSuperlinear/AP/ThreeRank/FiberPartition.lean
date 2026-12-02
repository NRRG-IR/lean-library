import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.CanonicalFibers

/-!
# Exact finite partition of descending three-rank interactions

The global set of ordered descending three-rank interactions is the
finite union of the canonical six-interaction fibers, indexed by
strictly increasing triples. This is a set-level reindexing theorem;
no numerical mass identity is asserted here.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The finite index set of strictly increasing triples of ranks. -/
def apThreeRankIncreasingTriples (K : ℕ) :
    Finset (Fin K × Fin K × Fin K) :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

/-- All ordered interactions involving three ranks and two descending edges. -/
def apThreeRankDescendingInteractions (K : ℕ) :
    Finset ((Fin K × Fin K) × (Fin K × Fin K)) :=
  Finset.univ.filter (fun t =>
    (apPairSupport t.1 t.2).card = 3 ∧
    t.1.2 < t.1.1 ∧ t.2.2 < t.2.1)

/-- The increasing triples are exactly the triples satisfying the two
strict order inequalities. -/
theorem mem_apThreeRankIncreasingTriples_iff {K : ℕ}
    (a b c : Fin K) :
    (a, b, c) ∈ apThreeRankIncreasingTriples K ↔ a < b ∧ b < c := by
  simp [apThreeRankIncreasingTriples]

/-- Membership in the global descending three-rank interaction set. -/
theorem mem_apThreeRankDescendingInteractions_iff {K : ℕ}
    (p q : Fin K × Fin K) :
    (p, q) ∈ apThreeRankDescendingInteractions K ↔
      (apPairSupport p q).card = 3 ∧ p.2 < p.1 ∧ q.2 < q.1 := by
  simp [apThreeRankDescendingInteractions]

/-- Every canonical fiber with increasing indices lies in the global set. -/
theorem apThreeRank_fiber_subset_global {K : ℕ}
    (a b c : Fin K) (hab : a < b) (hbc : b < c) :
    apThreeRankDescendingFiber a b c ⊆
      apThreeRankDescendingInteractions K := by
  intro t ht
  obtain ⟨hp, hq, hne⟩ :=
    (mem_apThreeRankDescendingFiber_iff a b c t.1 t.2).mp ht
  have hs := apThreeRank_fiber_support a b c t.1 t.2 ht
  have hc : (apPairSupport t.1 t.2).card = 3 := by
    rw [hs]
    have hac : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have hba : b ≠ a := ne_of_gt hab
    have hca : c ≠ a := Ne.symm hac
    have hcb : c ≠ b := ne_of_gt hbc
    simp [ne_of_lt hab, hac, ne_of_lt hbc]
  have hd (r : Fin K × Fin K)
      (hr : r ∈ apThreeRankDescendingEdges a b c) : r.2 < r.1 := by
    simp only [apThreeRankDescendingEdges, Finset.mem_insert,
      Finset.mem_singleton] at hr
    rcases hr with h | h | h
    · rw [h]; exact hab
    · rw [h]; exact lt_trans hab hbc
    · rw [h]; exact hbc
  exact (mem_apThreeRankDescendingInteractions_iff t.1 t.2).mpr
    ⟨hc, hd t.1 hp, hd t.2 hq⟩

/-- The global set is precisely the union of the canonical fibers.
The disjointness of distinct fibers was established in the preceding module. -/
theorem apThreeRank_global_eq_biUnion_fibers (K : ℕ) :
    apThreeRankDescendingInteractions K =
      (apThreeRankIncreasingTriples K).biUnion
        (fun t => apThreeRankDescendingFiber t.1 t.2.1 t.2.2) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨h3, hp, hq⟩ :=
      (mem_apThreeRankDescendingInteractions_iff t.1 t.2).mp ht
    obtain ⟨a, b, c, hab, hbc, hf⟩ :=
      apThreeRank_descending_mem_fiber t.1 t.2 h3 hp hq
    apply Finset.mem_biUnion.mpr
    exact ⟨(a, b, c),
      (mem_apThreeRankIncreasingTriples_iff a b c).mpr ⟨hab, hbc⟩, hf⟩
  · intro ht
    obtain ⟨s, hs, hf⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hab, hbc⟩ :=
      (mem_apThreeRankIncreasingTriples_iff s.1 s.2.1 s.2.2).mp hs
    exact apThreeRank_fiber_subset_global s.1 s.2.1 s.2.2 hab hbc hf

end
end NRRGProportionalCutoff
