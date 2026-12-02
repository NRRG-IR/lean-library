import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.NonzeroClassification

/-!
# Restriction of two-rank local mass to three nonzero pair types

An interaction supported on `{a,b}` vanishes whenever either ordered
pair is outside the three-element candidate family.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The three ordered pairs with potentially nonzero zero-score error weight. -/
def apTwoRankActivePairs {K : ℕ} (a b : Fin K) :
    Finset (Fin K × Fin K) :=
  {(a, a), (b, a), (b, b)}

/-- Every nonzero two-rank interaction uses only active ordered pairs. -/
theorem apTwoRank_nonzero_interaction_mem_active {C K : ℕ}
    (a b : Fin K) (hab : a < b) (p q : Fin K × Fin K)
    (hs : apPairSupport p q = ({a, b} : Finset (Fin K)))
    (hw : rankErrorWeight C (fun _ => (0 : ℝ)) p *
      rankErrorWeight C (fun _ => (0 : ℝ)) q ≠ 0) :
    p ∈ apTwoRankActivePairs a b ∧ q ∈ apTwoRankActivePairs a b := by
  have hp : rankErrorWeight C (fun _ => (0 : ℝ)) p ≠ 0 := by
    intro h
    apply hw
    simp [h]
  have hq : rankErrorWeight C (fun _ => (0 : ℝ)) q ≠ 0 := by
    intro h
    apply hw
    simp [h]
  obtain ⟨hp', hq'⟩ :=
    apTwoRank_nonzero_interaction_three_cases a b hab p q hs hp hq
  constructor
  · simp only [apTwoRankActivePairs, Finset.mem_insert, Finset.mem_singleton]
    exact hp'
  · simp only [apTwoRankActivePairs, Finset.mem_insert, Finset.mem_singleton]
    exact hq'

/-- A local interaction is zero if its first ordered pair is not active. -/
theorem apTwoRank_term_zero_of_left_not_active {C K : ℕ}
    (a b : Fin K) (hab : a < b) (p q : Fin K × Fin K)
    (hp : p ∉ apTwoRankActivePairs a b) :
    (if apPairSupport p q = ({a, b} : Finset (Fin K)) then
      rankErrorWeight C (fun _ => (0 : ℝ)) p *
        rankErrorWeight C (fun _ => (0 : ℝ)) q
     else 0) = 0 := by
  classical
  by_cases hs : apPairSupport p q = ({a, b} : Finset (Fin K))
  · simp only [ite_eq_left hs]
    by_contra hn
    exact hp (apTwoRank_nonzero_interaction_mem_active a b hab p q hs hn).1
  · simp only [ite_eq_right hs]

/-- A local interaction is zero if its second ordered pair is not active. -/
theorem apTwoRank_term_zero_of_right_not_active {C K : ℕ}
    (a b : Fin K) (hab : a < b) (p q : Fin K × Fin K)
    (hq : q ∉ apTwoRankActivePairs a b) :
    (if apPairSupport p q = ({a, b} : Finset (Fin K)) then
      rankErrorWeight C (fun _ => (0 : ℝ)) p *
        rankErrorWeight C (fun _ => (0 : ℝ)) q
     else 0) = 0 := by
  classical
  by_cases hs : apPairSupport p q = ({a, b} : Finset (Fin K))
  · simp only [ite_eq_left hs]
    by_contra hn
    exact hq (apTwoRank_nonzero_interaction_mem_active a b hab p q hs hn).2
  · simp only [ite_eq_right hs]

end
end NRRGProportionalCutoff
