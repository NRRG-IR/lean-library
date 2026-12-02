import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.RestrictedTerms

/-!
# Exact restriction of the two-rank local mass

For distinct ranks `a < b`, all nonzero terms in the original local mass
are indexed by the three active ordered pairs. This theorem replaces both
unrestricted finite sums by sums over that active family.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The unrestricted local mass equals the nine-term sum over active pairs. -/
theorem apTwoRankLocalMass_eq_active_sum {C K : ℕ}
    (a b : Fin K) (hab : a < b) :
    apTwoRankLocalMass C K a b =
      ∑ p ∈ apTwoRankActivePairs a b,
        ∑ q ∈ apTwoRankActivePairs a b,
          if apPairSupport p q = ({a, b} : Finset (Fin K)) then
            rankErrorWeight C (fun _ => (0 : ℝ)) p *
              rankErrorWeight C (fun _ => (0 : ℝ)) q
          else 0 := by
  classical
  unfold apTwoRankLocalMass
  let f : (Fin K × Fin K) → (Fin K × Fin K) → ℝ :=
    fun p q =>
      if apPairSupport p q = ({a, b} : Finset (Fin K)) then
        rankErrorWeight C (fun _ => (0 : ℝ)) p *
          rankErrorWeight C (fun _ => (0 : ℝ)) q
      else 0
  change (∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K, f p q) =
    ∑ p ∈ apTwoRankActivePairs a b,
      ∑ q ∈ apTwoRankActivePairs a b, f p q
  have hinner (p : Fin K × Fin K) :
      (∑ q : Fin K × Fin K, f p q) =
        ∑ q ∈ apTwoRankActivePairs a b, f p q := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    exact apTwoRank_term_zero_of_right_not_active a b hab p q hq
  simp_rw [hinner]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  apply Finset.sum_eq_zero
  intro q _
  exact apTwoRank_term_zero_of_left_not_active a b hab p q hp

end
end NRRGProportionalCutoff
