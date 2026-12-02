import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.Classification

/-!
# Local deterministic mass for a prescribed two-rank support

We isolate the contribution of one unordered pair of ranks before
summing over all two-element supports. The formula is exact and does
not rely on asymptotic estimates.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Weight of all ordered-pair interactions whose support is exactly `{a,b}`. -/
def apTwoRankLocalMass (C K : ℕ) (a b : Fin K) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if apPairSupport p q = ({a, b} : Finset (Fin K)) then
      rankErrorWeight C (fun _ => 0) p *
        rankErrorWeight C (fun _ => 0) q
    else 0

/-- The local mass is invariant under exchanging the two ranks. -/
theorem apTwoRankLocalMass_comm (C K : ℕ) (a b : Fin K) :
    apTwoRankLocalMass C K a b = apTwoRankLocalMass C K b a := by
  classical
  unfold apTwoRankLocalMass
  simp only [Finset.pair_comm a b]

/-- Every local two-rank mass is nonnegative. -/
theorem apTwoRankLocalMass_nonneg (C K : ℕ) (a b : Fin K) :
    0 ≤ apTwoRankLocalMass C K a b := by
  classical
  unfold apTwoRankLocalMass
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact rankErrorWeight_zero_mul_nonneg p q
  · exact le_refl 0

/-- The local mass can be indexed by the exact two-rank support condition. -/
theorem apTwoRankLocalMass_eq_card_condition (C K : ℕ)
    (a b : Fin K) (hab : a ≠ b) :
    apTwoRankLocalMass C K a b =
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        if (apPairSupport p q).card = 2 ∧
            apPairSupport p q = ({a, b} : Finset (Fin K)) then
          rankErrorWeight C (fun _ => 0) p *
            rankErrorWeight C (fun _ => 0) q
        else 0 := by
  classical
  unfold apTwoRankLocalMass
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : apPairSupport p q = ({a, b} : Finset (Fin K))
  · have hc : (apPairSupport p q).card = 2 :=
      apPairSupport_card_two_of_eq_pair p q a b hab h
    have hboth : (apPairSupport p q).card = 2 ∧
        apPairSupport p q = ({a, b} : Finset (Fin K)) := ⟨hc, h⟩
    simp only [ite_eq_left h, ite_eq_left hboth]
  · have hnot : ¬((apPairSupport p q).card = 2 ∧
        apPairSupport p q = ({a, b} : Finset (Fin K))) :=
      fun hh => h hh.2
    simp only [ite_eq_right h, ite_eq_right hnot]

end
end NRRGProportionalCutoff
