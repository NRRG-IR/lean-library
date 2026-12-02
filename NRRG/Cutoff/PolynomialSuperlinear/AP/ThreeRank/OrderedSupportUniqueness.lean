import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.ConverseTripleClassification
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.TripleSupportBridge

/-!
# Uniqueness of the ordered three-rank support

The ascending enumeration of a three-element rank support is unique.
This removes any multiplicity ambiguity in the forthcoming global
three-rank reindexing.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- An ordered triple is uniquely determined by its underlying rank set. -/
theorem apThreeRank_ordered_triple_unique {K : ℕ}
    (a b c a' b' c' : Fin K)
    (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c')
    (hs : ({a, b, c} : Finset (Fin K)) = {a', b', c'}) :
    a = a' ∧ b = b' ∧ c = c' := by
  classical
  have ha : a = a' ∨ a = b' ∨ a = c' := by
    have hm : a ∈ ({a', b', c'} : Finset (Fin K)) := by
      rw [← hs]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hb : b = a' ∨ b = b' ∨ b = c' := by
    have hm : b ∈ ({a', b', c'} : Finset (Fin K)) := by
      rw [← hs]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hc : c = a' ∨ c = b' ∨ c = c' := by
    have hm : c ∈ ({a', b', c'} : Finset (Fin K)) := by
      rw [← hs]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have ha' : a' = a ∨ a' = b ∨ a' = c := by
    have hm : a' ∈ ({a, b, c} : Finset (Fin K)) := by
      rw [hs]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hb' : b' = a ∨ b' = b ∨ b' = c := by
    have hm : b' ∈ ({a, b, c} : Finset (Fin K)) := by
      rw [hs]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hc' : c' = a ∨ c' = b ∨ c' = c := by
    have hm : c' ∈ ({a, b, c} : Finset (Fin K)) := by
      rw [hs]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  omega

/-- The ordered enumeration of any given three-rank support is unique. -/
theorem apThreeRank_ordered_support_unique {K : ℕ}
    (p q : Fin K × Fin K)
    (a b c a' b' c' : Fin K)
    (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c')
    (hs : apPairSupport p q = ({a, b, c} : Finset (Fin K)))
    (hs' : apPairSupport p q = ({a', b', c'} : Finset (Fin K))) :
    a = a' ∧ b = b' ∧ c = c' := by
  exact apThreeRank_ordered_triple_unique a b c a' b' c'
    hab hbc hab' hbc' (hs.symm.trans hs')

end
end NRRGProportionalCutoff
