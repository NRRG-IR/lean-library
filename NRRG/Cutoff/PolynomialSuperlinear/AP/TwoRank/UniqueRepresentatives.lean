import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.SupportPartition

/-!
# Unique increasing representatives of two-rank supports

The map `(a,b) ↦ {a,b}` is injective on strictly increasing pairs.
This is the uniqueness half of the bijection needed to identify the
unordered-support partition with the increasing-pair aggregate.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A strictly increasing pair represents a two-element support. -/
theorem apTwoRank_increasing_pair_mem_supports {K : ℕ}
    (a b : Fin K) (hab : a < b) :
    ({a, b} : Finset (Fin K)) ∈ apTwoRankSupports K := by
  classical
  have hne : a ≠ b := ne_of_lt hab
  simp [apTwoRankSupports, hne]

/-- Increasing representatives of the same unordered support coincide. -/
theorem apTwoRank_increasing_pair_unique {K : ℕ}
    (a b c d : Fin K) (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset (Fin K)) = {c, d}) :
    a = c ∧ b = d := by
  classical
  have ha : a = c ∨ a = d := by
    have hm : a ∈ ({c, d} : Finset (Fin K)) := by
      rw [← h]
      simp
    simpa using hm
  have hb : b = c ∨ b = d := by
    have hm : b ∈ ({c, d} : Finset (Fin K)) := by
      rw [← h]
      simp
    simpa using hm
  rcases ha with hac | had
  · constructor
    · exact hac
    · rcases hb with hbc | hbd
      · exfalso
        have hcc : c < c := by simp [hac, hbc] at hab
        exact (lt_irrefl c) hcc
      · exact hbd
  · rcases hb with hbc | hbd
    · exfalso
      have : d < c := by simpa [had, hbc] using hab
      exact (not_lt_of_ge (le_of_lt hcd)) this
    · exfalso
      have : a = b := had.trans hbd.symm
      exact (ne_of_lt hab) this

/-- The support map is injective on the finite set of increasing pairs. -/
theorem apTwoRank_support_map_injective_on {K : ℕ} :
    Set.InjOn (fun p : Fin K × Fin K =>
      ({p.1, p.2} : Finset (Fin K)))
      (apTwoRankIncreasingPairs K : Set (Fin K × Fin K)) := by
  intro p hp q hq heq
  have hltp : p.1 < p.2 :=
    (Finset.mem_filter.mp (show p ∈ apTwoRankIncreasingPairs K from hp)).2
  have hltq : q.1 < q.2 :=
    (Finset.mem_filter.mp (show q ∈ apTwoRankIncreasingPairs K from hq)).2
  obtain ⟨h1, h2⟩ :=
    apTwoRank_increasing_pair_unique p.1 p.2 q.1 q.2 hltp hltq heq
  exact Prod.ext h1 h2

end
end NRRGProportionalCutoff
