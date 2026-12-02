import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.DiagonalWeights

/-!
# Characterization of singleton support

A product of two ordered rank-pair terms has support of cardinality one
if and only if both pairs are the same diagonal pair.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Singleton support forces both ordered pairs to be the same diagonal. -/
theorem apPairSupport_card_one_iff {K : ℕ}
    (p q : Fin K × Fin K) :
    (apPairSupport p q).card = 1 ↔
      ∃ r : Fin K, p = (r, r) ∧ q = (r, r) := by
  classical
  constructor
  · intro hcard
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
    have hp1 : p.1 ∈ apPairSupport p q := by
      simp [apPairSupport]
    have hp2 : p.2 ∈ apPairSupport p q := by
      simp [apPairSupport]
    have hq1 : q.1 ∈ apPairSupport p q := by
      simp [apPairSupport]
    have hq2 : q.2 ∈ apPairSupport p q := by
      simp [apPairSupport]
    rw [hr] at hp1 hp2 hq1 hq2
    simp only [Finset.mem_singleton] at hp1 hp2 hq1 hq2
    refine ⟨r, ?_, ?_⟩
    · exact Prod.ext hp1 hp2
    · exact Prod.ext hq1 hq2
  · rintro ⟨r, rfl, rfl⟩
    exact apPairSupport_diag_diag_card r


end
end NRRGProportionalCutoff
