import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.RestrictedMass
import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.DescendingSupport

/-!
# Evaluation of the exact two-rank local AP mass

The nine active interactions contain precisely two singleton-support
terms, leaving four cross-rank products and three upper-rank squares.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The local mass of a prescribed two-element support, with zero-based ranks. -/
theorem apTwoRankLocalMass_exact {C K : ℕ} (a b : Fin K) (hab : a < b) :
    apTwoRankLocalMass C K a b =
      4 * (1 / ((C : ℝ) * ((a.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) +
      3 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) ^ 2 := by
  classical
  rw [apTwoRankLocalMass_eq_active_sum a b hab]
  have hne : a ≠ b := ne_of_lt hab
  have hne' : b ≠ a := Ne.symm hne
  have hpa : (a, a) ≠ (b, a) := by simpa using hne
  have hpb : (a, a) ≠ (b, b) := by simpa using hne
  have hpc : (b, a) ≠ (b, b) := by
    intro h
    exact hne (congrArg Prod.snd h)
  have hsA : ({a} : Finset (Fin K)) ≠ {b, a} := by
    intro h
    have hb : b ∈ ({a} : Finset (Fin K)) := by
      rw [h]
      simp
    exact hne' (Finset.mem_singleton.mp hb)
  have hsB : ({b} : Finset (Fin K)) ≠ {b, a} := by
    intro h
    have ha : a ∈ ({b} : Finset (Fin K)) := by
      rw [h]
      simp
    exact hne (Finset.mem_singleton.mp ha)
  simp [apTwoRankActivePairs, Finset.sum_insert, hpa, hpb,
    apPairSupport, rankErrorWeight_zero_diagonal,
    rankErrorWeight_zero_descending a b hab,
    Finset.pair_comm, hne, hne', hsA, hsB]
  ring

end
end NRRGProportionalCutoff
