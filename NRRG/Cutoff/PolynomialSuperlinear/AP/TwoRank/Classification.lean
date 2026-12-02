import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.Geometry

/-!
# Classification of two-rank AP supports

The support of two ordered pairs is precisely the union of their four
coordinate ranks. This module characterizes containment in a prescribed
pair of distinct ranks and extracts the two actual support ranks when the
support cardinality is two.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Membership in a pair support is membership in one of its four coordinates. -/
theorem mem_apPairSupport_iff {K : ℕ} (r : Fin K)
    (p q : Fin K × Fin K) :
    r ∈ apPairSupport p q ↔
      r = p.1 ∨ r = p.2 ∨ r = q.1 ∨ r = q.2 := by
  simp only [apPairSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- A support is contained in a prescribed two-element set exactly when
    each of its four coordinates belongs to that set. -/
theorem apPairSupport_subset_pair_iff {K : ℕ}
    (p q : Fin K × Fin K) (a b : Fin K) :
    apPairSupport p q ⊆ ({a, b} : Finset (Fin K)) ↔
      p.1 ∈ ({a, b} : Finset (Fin K)) ∧
      p.2 ∈ ({a, b} : Finset (Fin K)) ∧
      q.1 ∈ ({a, b} : Finset (Fin K)) ∧
      q.2 ∈ ({a, b} : Finset (Fin K)) := by
  simp only [apPairSupport, Finset.union_subset_iff, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  tauto

/-- Two distinct ranks are exactly the support if and only if all four
    coordinates lie in the pair and both ranks occur. -/
theorem apPairSupport_eq_pair_iff {K : ℕ}
    (p q : Fin K × Fin K) (a b : Fin K) (hab : a ≠ b) :
    apPairSupport p q = ({a, b} : Finset (Fin K)) ↔
      apPairSupport p q ⊆ ({a, b} : Finset (Fin K)) ∧
      a ∈ apPairSupport p q ∧ b ∈ apPairSupport p q := by
  constructor
  · intro h
    rw [h]
    simp
  · rintro ⟨hsub, ha, hb⟩
    apply Finset.Subset.antisymm hsub
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

/-- Every two-rank support is exactly a pair of distinct ranks. -/
theorem apPairSupport_card_two_exists {K : ℕ}
    (p q : Fin K × Fin K)
    (h : (apPairSupport p q).card = 2) :
    ∃ a b : Fin K, a ≠ b ∧
      apPairSupport p q = ({a, b} : Finset (Fin K)) := by
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp h
  exact ⟨a, b, hab, heq⟩

/-- A support consisting of two distinct ranks has cardinality two. -/
theorem apPairSupport_card_two_of_eq_pair {K : ℕ}
    (p q : Fin K × Fin K) (a b : Fin K)
    (hab : a ≠ b)
    (h : apPairSupport p q = ({a, b} : Finset (Fin K))) :
    (apPairSupport p q).card = 2 := by
  rw [h]
  simp [hab]

end
end NRRGProportionalCutoff
