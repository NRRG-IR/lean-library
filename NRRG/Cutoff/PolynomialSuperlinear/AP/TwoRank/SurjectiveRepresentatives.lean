import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.UniqueRepresentatives

/-!
# Existence of increasing representatives for two-element supports

Every two-element subset of `Fin K` has an increasing representative.
Together with the previously established uniqueness theorem, this
completes the set-theoretic bijection needed for reindexing the AP mass.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Every two-element support has an increasing pair of representatives. -/
theorem apTwoRank_support_has_increasing_pair {K : ℕ}
    (s : Finset (Fin K)) (hs : s ∈ apTwoRankSupports K) :
    ∃ a b : Fin K, a < b ∧ s = {a, b} := by
  classical
  have hcard : s.card = 2 := (Finset.mem_filter.mp hs).2
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  rcases lt_trichotomy a b with hlt | he | hgt
  · exact ⟨a, b, hlt, heq⟩
  · exact False.elim (hab he)
  · refine ⟨b, a, hgt, ?_⟩
    rw [heq, Finset.pair_comm]

/-- The support map reaches every two-element support. -/
theorem apTwoRank_support_map_surjective {K : ℕ} :
    ∀ s ∈ apTwoRankSupports K,
      ∃ p ∈ apTwoRankIncreasingPairs K,
        ({p.1, p.2} : Finset (Fin K)) = s := by
  intro s hs
  obtain ⟨a, b, hab, heq⟩ :=
    apTwoRank_support_has_increasing_pair s hs
  refine ⟨(a, b), ?_, heq.symm⟩
  simp [apTwoRankIncreasingPairs, hab]

end
end NRRGProportionalCutoff
