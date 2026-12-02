import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.DiagonalAggregate
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.StructuralPartition

/-!
# Exact overlap cardinality in the off-diagonal three-rank class

Two two-element supports with a three-element union intersect in exactly
one rank.  This strengthens the previously formalized nonempty-intersection
result and makes the shared-rank decomposition unambiguous.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The two off-diagonal rank supports have exactly one common rank. -/
theorem apThreeRank_offdiagonal_inter_card_one {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (({p.1, p.2} : Finset (Fin K)) ∩ {q.1, q.2}).card = 1 := by
  classical
  let A : Finset (Fin K) := {p.1, p.2}
  let B : Finset (Fin K) := {q.1, q.2}
  have hA : A.card = 2 := by
    simp [A, hp]
  have hB : B.card = 2 := by
    simp [B, hq]
  have hU : (A ∪ B).card = 3 := by
    simpa [A, B, apPairSupport] using h3
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  rw [hU, hA, hB] at hcard
  change (A ∩ B).card = 1
  omega

/-- There exists a unique shared rank in every off-diagonal three-rank interaction. -/
theorem apThreeRank_offdiagonal_unique_common_rank {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    ∃! r : Fin K,
      r ∈ ({p.1, p.2} : Finset (Fin K)) ∧
      r ∈ ({q.1, q.2} : Finset (Fin K)) := by
  classical
  have hcard := apThreeRank_offdiagonal_inter_card_one p q h3 hp hq
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  refine ⟨r, ?_, ?_⟩
  · have : r ∈ (({p.1, p.2} : Finset (Fin K)) ∩ {q.1, q.2}) := by
      rw [hr]
      simp
    exact Finset.mem_inter.mp this
  · intro s hs
    have hs' : s ∈ (({p.1, p.2} : Finset (Fin K)) ∩ {q.1, q.2}) :=
      Finset.mem_inter.mpr hs
    rw [hr] at hs'
    simpa using hs'

end
end NRRGProportionalCutoff
