import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.ActualSixInteractions
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.OrientationMass

/-!
# Three-rank support bridge for the six active cross-interactions

The six terms in the exact local AP formula all have the same support,
namely the unordered triple of ranks. This is the combinatorial input
for the subsequent global reindexing of the off-diagonal mass.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The support of the first active cross-interaction is exactly the triple. -/
theorem apThreeRank_support_ba_ca {K : ℕ} (a b c : Fin K) :
    apPairSupport (b, a) (c, a) = ({a, b, c} : Finset (Fin K)) := by
  classical
  ext r
  simp only [apPairSupport, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- The support of the second active cross-interaction is exactly the triple. -/
theorem apThreeRank_support_ca_cb {K : ℕ} (a b c : Fin K) :
    apPairSupport (c, a) (c, b) = ({a, b, c} : Finset (Fin K)) := by
  classical
  ext r
  simp only [apPairSupport, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- The support of the third active cross-interaction is exactly the triple. -/
theorem apThreeRank_support_ba_cb {K : ℕ} (a b c : Fin K) :
    apPairSupport (b, a) (c, b) = ({a, b, c} : Finset (Fin K)) := by
  classical
  ext r
  simp only [apPairSupport, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- Swapping the ordered pairs does not change their support. -/
theorem apThreeRank_support_swap {K : ℕ}
    (p q : Fin K × Fin K) : apPairSupport p q = apPairSupport q p := by
  simp only [apPairSupport, Finset.union_comm]

/-- Every one of the six actual cross-interactions belongs to the
    three-rank support class. -/
theorem apThreeRank_six_cross_support_card {K : ℕ}
    (a b c : Fin K) (hab : a < b) (hbc : b < c) :
    (apPairSupport (b, a) (c, a)).card = 3 ∧
    (apPairSupport (c, a) (b, a)).card = 3 ∧
    (apPairSupport (c, a) (c, b)).card = 3 ∧
    (apPairSupport (c, b) (c, a)).card = 3 ∧
    (apPairSupport (b, a) (c, b)).card = 3 ∧
    (apPairSupport (c, b) (b, a)).card = 3 := by
  classical
  have hac : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have hba : b ≠ a := ne_of_gt hab
  have hca : c ≠ a := ne_of_gt (lt_trans hab hbc)
  have hcb : c ≠ b := ne_of_gt hbc
  have hcard : ({a, b, c} : Finset (Fin K)).card = 3 := by
    simp [ne_of_lt hab, hac, ne_of_lt hbc]
  simp only [apThreeRank_support_ba_ca, apThreeRank_support_ca_cb,
    apThreeRank_support_ba_cb, apThreeRank_support_swap]
  exact ⟨hcard, hcard, hcard, hcard, hcard, hcard⟩

end
end NRRGProportionalCutoff
